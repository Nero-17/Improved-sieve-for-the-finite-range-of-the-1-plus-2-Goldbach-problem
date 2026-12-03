import ChenSections.MiddleRevisedRadialBoundary
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp

open Filter Set

namespace ChenSections.MiddleRevised

noncomputable section

private def longGateLogNumerator (y z t : ℝ) : ℝ :=
  Real.log ((t - y) * (t - z) / (y * z))

private theorem longGateLogNumerator_hasDerivAt {y z t : ℝ}
    (leftPos : 0 < y) (rightPos : 0 < z) (supported : y + z < t) :
    HasDerivAt (longGateLogNumerator y z) ((t - y)⁻¹ + (t - z)⁻¹) t := by
  have logShift (gate : ℝ) (nonzero : t - gate ≠ 0) :
      HasDerivAt (fun x => Real.log (x - gate)) (t - gate)⁻¹ t := by
    simpa only [one_div, id_eq] using ((hasDerivAt_id' t).sub_const gate).log nonzero
  have derivative := ((logShift y (by linarith)).add (logShift z (by linarith))).sub_const
    (Real.log (y * z))
  apply derivative.congr_of_eventuallyEq
  apply eventuallyEq_of_mem (isOpen_Ioi.mem_nhds supported)
  intro x inside
  change y + z < x at inside
  have leftNonzero : x - y ≠ 0 := by linarith
  have rightNonzero : x - z ≠ 0 := by linarith
  rw [longGateLogNumerator, Real.log_div (mul_ne_zero leftNonzero rightNonzero)
    (mul_ne_zero leftPos.ne' rightPos.ne'), Real.log_mul leftNonzero rightNonzero]
  rfl

private def longGateTotalDerivative (y z t : ℝ) : ℝ :=
  ((t - y)⁻¹ + (t - z)⁻¹) * t⁻¹ - longGateLogNumerator y z t * (t⁻¹) ^ 2

private theorem longGateDensity_total_hasDerivAt {y z t : ℝ}
    (leftPos : 0 < y) (rightPos : 0 < z) (supported : y + z < t) :
    HasDerivAt (fun x => longGateDensity x y z) (longGateTotalDerivative y z t) t := by
  have totalNonzero : t ≠ 0 := by linarith
  have derivative := (longGateLogNumerator_hasDerivAt leftPos rightPos supported).mul
    (hasDerivAt_inv totalNonzero)
  have formula : HasDerivAt (fun x => longGateLogNumerator y z x * x⁻¹)
      (longGateTotalDerivative y z t) t := by
    convert derivative using 1
    simp only [inv_pow, longGateTotalDerivative]
    ring
  apply formula.congr_of_eventuallyEq
  apply eventuallyEq_of_mem (isOpen_Ioi.mem_nhds supported)
  intro x inside
  change y + z < x at inside
  simp only [longGateDensity, ite_eq_left inside, longGateLogNumerator, div_eq_mul_inv]

private theorem longGateDensity_total_deriv_hasDerivAt {y z t : ℝ}
    (leftPos : 0 < y) (rightPos : 0 < z) (supported : y + z < t) :
    HasDerivAt (deriv fun x => longGateDensity x y z)
      ((2 * longGateLogNumerator y z t - 2 * (t / (t - y) + t / (t - z)) -
        (t / (t - y)) ^ 2 - (t / (t - z)) ^ 2) / t ^ 3) t := by
  have totalNonzero : t ≠ 0 := by linarith
  have leftNonzero : t - y ≠ 0 := by linarith
  have rightNonzero : t - z ≠ 0 := by linarith
  have inverseShift (gate : ℝ) (nonzero : t - gate ≠ 0) :
      HasDerivAt (fun x => (x - gate)⁻¹) (-(t - gate)⁻¹ ^ 2) t := by
    have inverseDerivative := (hasDerivAt_inv nonzero).comp t ((hasDerivAt_id' t).sub_const gate)
    convert inverseDerivative using 1 <;> first | rfl | simp only [inv_pow, mul_one]
  have inverseTotal : HasDerivAt (fun x => x⁻¹) (-t⁻¹ ^ 2) t := by
    simpa only [inv_pow] using hasDerivAt_inv totalNonzero
  have derivative := (((inverseShift y leftNonzero).add (inverseShift z rightNonzero)).mul inverseTotal).sub
    ((longGateLogNumerator_hasDerivAt leftPos rightPos supported).mul (inverseTotal.pow 2))
  have formula : HasDerivAt (longGateTotalDerivative y z)
      ((2 * longGateLogNumerator y z t - 2 * (t / (t - y) + t / (t - z)) -
        (t / (t - y)) ^ 2 - (t / (t - z)) ^ 2) / t ^ 3) t := by
    convert derivative using 1
    · rfl
    · norm_num [Pi.add_apply, Pi.pow_apply]
      field_simp [totalNonzero, leftNonzero, rightNonzero]
      ring
  exact formula.congr_of_eventuallyEq (eventuallyEq_of_mem (isOpen_Ioi.mem_nhds supported)
    (fun x inside => (longGateDensity_total_hasDerivAt leftPos rightPos inside).deriv))

/-- Concavity in the total logarithm on a supported interval with log numerator at most three. -/
theorem longGateDensity_total_concaveOn {y z lower upper : ℝ}
    (leftPos : 0 < y) (rightPos : 0 < z) (supported : y + z < lower)
    (logCap : ∀ t ∈ Icc lower upper,
      Real.log ((t - y) * (t - z) / (y * z)) ≤ 3) :
    ConcaveOn ℝ (Icc lower upper) (fun t => longGateDensity t y z) := by
  have intervalSupport {t : ℝ} (inside : t ∈ Icc lower upper) : y + z < t :=
    supported.trans_le inside.1
  have first {t : ℝ} (inside : t ∈ Icc lower upper) :=
    longGateDensity_total_hasDerivAt leftPos rightPos (intervalSupport inside)
  have second {t : ℝ} (inside : t ∈ Icc lower upper) :=
    longGateDensity_total_deriv_hasDerivAt leftPos rightPos (intervalSupport inside)
  apply concaveOn_of_deriv2_nonpos (convex_Icc _ _)
  · exact fun t ht => (first ht).continuousAt.continuousWithinAt
  · exact fun t ht => (first (interior_subset ht)).differentiableAt.differentiableWithinAt
  · exact fun t ht => (second (interior_subset ht)).differentiableAt.differentiableWithinAt
  · intro t interior
    have inside := interior_subset interior
    change deriv (deriv fun x => longGateDensity x y z) t ≤ 0
    rw [(second inside).deriv]
    have supportAt := intervalSupport inside
    have leftDenominator : 0 < t - y := by linarith
    have rightDenominator : 0 < t - z := by linarith
    have leftRatio : 1 ≤ t / (t - y) := (le_div_iff₀ leftDenominator).2 (by linarith)
    have rightRatio : 1 ≤ t / (t - z) := (le_div_iff₀ rightDenominator).2 (by linarith)
    have leftSquare := pow_le_pow_left₀ (zero_le_one : (0 : ℝ) ≤ 1) leftRatio 2
    have rightSquare := pow_le_pow_left₀ (zero_le_one : (0 : ℝ) ≤ 1) rightRatio 2
    apply div_nonpos_of_nonpos_of_nonneg _ (pow_nonneg (by linarith) _)
    unfold longGateLogNumerator
    linarith only [logCap t inside, leftRatio, rightRatio, leftSquare, rightSquare]

private theorem concaveOn_shift_sub {f : ℝ → ℝ} {lower upper shift : ℝ}
    (concave : ConcaveOn ℝ (Icc (lower - shift) (upper - shift)) f) :
    ConcaveOn ℝ (Icc lower upper) (fun x => f (x - shift)) := by
  refine ⟨convex_Icc _ _, ?_⟩
  intro x hx y hy a b aNonneg bNonneg weightSum
  have shiftInside {t : ℝ} (inside : t ∈ Icc lower upper) :
      t - shift ∈ Icc (lower - shift) (upper - shift) :=
    ⟨sub_le_sub_right inside.1 shift, sub_le_sub_right inside.2 shift⟩
  have shiftCombination : a * x + b * y - shift = a * (x - shift) + b * (y - shift) := by
    calc
      _ = a * x + b * y - (a + b) * shift := by rw [weightSum, one_mul]
      _ = _ := by ring
  simp only [smul_eq_mul, shiftCombination]
  simpa only [smul_eq_mul] using concave.2 (shiftInside hx) (shiftInside hy)
    aNonneg bNonneg weightSum

/-- The boundary sum for one short and two equal long gates is concave under the two log caps. -/
theorem radialBoundary_concaveOn {shortGate longGate lower upper : ℝ}
    (shortPos : 0 < shortGate) (longPos : 0 < longGate)
    (supported : shortGate + 2 * longGate < lower)
    (shortLogCap : ∀ t ∈ Icc (lower - shortGate) (upper - shortGate),
      Real.log ((t - longGate) * (t - longGate) / (longGate * longGate)) ≤ 3)
    (longLogCap : ∀ t ∈ Icc (lower - longGate) (upper - longGate),
      Real.log ((t - shortGate) * (t - longGate) / (shortGate * longGate)) ≤ 3) :
    ConcaveOn ℝ (Icc lower upper) (fun t => radialBoundary t shortGate longGate) := by
  have shortTerm : ConcaveOn ℝ (Icc lower upper)
      (fun t => longGateDensity (t - shortGate) longGate longGate) := by
    refine concaveOn_shift_sub (f := fun t => longGateDensity t longGate longGate)
      (shift := shortGate) ?_
    exact longGateDensity_total_concaveOn longPos longPos (by linarith) shortLogCap
  have longTerm : ConcaveOn ℝ (Icc lower upper)
      (fun t => longGateDensity (t - longGate) shortGate longGate) := by
    refine concaveOn_shift_sub (f := fun t => longGateDensity t shortGate longGate)
      (shift := longGate) ?_
    exact longGateDensity_total_concaveOn shortPos longPos (by linarith) longLogCap
  have combined := (shortTerm.add (longTerm.smul (by norm_num : (0 : ℝ) ≤ 2))).smul
    (by norm_num : (0 : ℝ) ≤ (4 : ℝ)⁻¹)
  apply combined.congr
  intro t _
  simp only [Pi.add_apply, smul_eq_mul, radialBoundary, div_eq_mul_inv]
  ring

private theorem log_numerator_le_three {y z lower upper : ℝ}
    (leftPos : 0 < y) (rightPos : 0 < z) (supported : y + z < lower)
    (endpointBound : (upper - y) * (upper - z) / (y * z) ≤ 8) :
    ∀ t ∈ Icc lower upper, Real.log ((t - y) * (t - z) / (y * z)) ≤ 3 := by
  intro t inside
  have totalSupport := supported.trans_le inside.1
  have leftFactor : 0 < t - y := by linarith
  have rightFactor : 0 < t - z := by linarith
  have ratioPos : 0 < (t - y) * (t - z) / (y * z) :=
    div_pos (mul_pos leftFactor rightFactor) (mul_pos leftPos rightPos)
  have numeratorBound : (t - y) * (t - z) ≤ (upper - y) * (upper - z) :=
    mul_le_mul (sub_le_sub_right inside.2 y) (sub_le_sub_right inside.2 z) rightFactor.le
      (by linarith [inside.2])
  have ratioBound := (div_le_div_of_nonneg_right numeratorBound (mul_pos leftPos rightPos).le).trans endpointBound
  have logEight : Real.log 8 ≤ 3 := by
    calc
      _ = Real.log ((2 : ℝ) ^ 3) := by norm_num
      _ = 3 * Real.log 2 := by simp only [Real.log_pow, Nat.cast_ofNat]
      _ ≤ _ := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact (Real.log_le_log ratioPos ratioBound).trans logEight

private theorem radialBoundary_concaveOn_of_endpoint_ratios {shortGate longGate lower upper : ℝ}
    (shortPos : 0 < shortGate) (longPos : 0 < longGate)
    (supported : shortGate + 2 * longGate < lower)
    (shortRatio : (upper - shortGate - longGate) * (upper - shortGate - longGate) /
      (longGate * longGate) ≤ 8)
    (longRatio : (upper - longGate - shortGate) * (upper - longGate - longGate) /
      (shortGate * longGate) ≤ 8) :
    ConcaveOn ℝ (Icc lower upper) (fun t => radialBoundary t shortGate longGate) :=
  radialBoundary_concaveOn shortPos longPos supported
    (log_numerator_le_three longPos longPos (by linarith) shortRatio)
    (log_numerator_le_three shortPos longPos (by linarith) longRatio)

/-- Concavity of the weighted boundary sum used by the upper switch on `[0.96, 1]`. -/
theorem upperSwitchRadialBoundary_concaveOn :
    ConcaveOn ℝ (Icc 0.96 1) upperSwitchRadialBoundary := by
  have left : ConcaveOn ℝ (Icc 0.96 1) (fun t => radialBoundary t (337 / 3600) (31 / 96)) :=
    radialBoundary_concaveOn_of_endpoint_ratios (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  have middle : ConcaveOn ℝ (Icc 0.96 1) (fun t => radialBoundary t (337 / 3600) (127 / 384)) :=
    radialBoundary_concaveOn_of_endpoint_ratios (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  have right : ConcaveOn ℝ (Icc 0.96 1) (fun t => radialBoundary t (337 / 3600) (65 / 192)) :=
    radialBoundary_concaveOn_of_endpoint_ratios (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  have combined := ((left.smul (by norm_num : (0 : ℝ) ≤ (4 : ℝ)⁻¹)).add
      (middle.smul (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹))).add
    (right.smul (by norm_num : (0 : ℝ) ≤ (4 : ℝ)⁻¹))
  apply combined.congr
  intro t _
  simp only [Pi.add_apply, smul_eq_mul, upperSwitchRadialBoundary, div_eq_mul_inv]
  ring

#print axioms longGateDensity_total_concaveOn
#print axioms radialBoundary_concaveOn
#print axioms upperSwitchRadialBoundary_concaveOn

end

end ChenSections.MiddleRevised
