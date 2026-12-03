import Mathlib.NumberTheory.AbelSummation
import OrdinaryDirectedLog

namespace UnifiedSievePilot

open Finset Real MeasureTheory Set
open scoped Classical

noncomputable section

private def tailThirtyHarmonicCoefficient (n : ℕ) : ℝ :=
  if n.Coprime 30 then (n : ℝ)⁻¹ else 0

def tailThirtyHarmonic (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, tailThirtyHarmonicCoefficient n

private def residualIndicator (n : ℕ) : ℕ := if n.Coprime 30 then 1 else 0

private def residuesBelow (bound : ℕ) : ℕ := ∑ n ∈ range bound, residualIndicator n

/-- The closed real prefix count on the reduced residue classes modulo 30. -/
def tailThirtyCount (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 0 ⌊x⌋₊, if n.Coprime 30 then 1 else 0

private theorem coprimeCount_eq_prefix (x : ℝ) :
    tailThirtyCount x = (residuesBelow (⌊x⌋₊ + 1) : ℝ) := by
  have source : Finset.Icc 0 ⌊x⌋₊ = range (⌊x⌋₊ + 1) := by
    ext n
    simp
  rw [tailThirtyCount, source, residuesBelow]
  push_cast
  apply sum_congr rfl
  intro n _
  by_cases h : n.Coprime 30 <;> simp [residualIndicator, h]

private theorem residualIndicator_periodic (n : ℕ) : residualIndicator (30 + n) = residualIndicator n := by
  simp only [residualIndicator, Nat.Coprime, Nat.gcd_self_add_left]

private theorem period_count : residuesBelow 30 = 8 := by decide +kernel

private theorem residuesBelow_add_period (n : ℕ) : residuesBelow (30 + n) = 8 + residuesBelow n := by
  calc
    _ = residuesBelow 30 + residuesBelow n := by
      simp only [residuesBelow, sum_range_add, residualIndicator_periodic]
    _ = _ := by rw [period_count]

private theorem residuesBelow_add_periods (full tail : ℕ) :
    residuesBelow (30 * full + tail) = 8 * full + residuesBelow tail := by
  induction full with
  | zero => simp
  | succ full previous =>
    rw [show 30 * (full + 1) + tail = 30 + (30 * full + tail) by omega,
      residuesBelow_add_period, previous]
    omega

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem residue_count_check :
    (List.range 30).all (fun r => decide
      ((4 : ℤ) * ((r : ℤ) + 1) - 15 ≤ 15 * (residuesBelow (r + 1) : ℤ) ∧
        15 * (residuesBelow (r + 1) : ℤ) ≤ (4 : ℤ) * (r : ℤ) + 15)) = true := by
  decide +kernel

theorem tailThirtyCount_error {x : ℝ} (nonnegative : 0 ≤ x) :
    |tailThirtyCount x - (4 / 15) * x| ≤ 1 := by
  let full := ⌊x⌋₊ / 30
  let tail := ⌊x⌋₊ % 30
  have tailLt : tail < 30 := Nat.mod_lt _ (by decide)
  have decomposition : 30 * full + tail = ⌊x⌋₊ := by
    simpa only [full, tail, Nat.mul_comm] using Nat.div_add_mod ⌊x⌋₊ 30
  have castDecomposition : (30 : ℝ) * (full : ℝ) + (tail : ℝ) = (⌊x⌋₊ : ℝ) := by
    exact_mod_cast decomposition
  have bounds := of_decide_eq_true (List.all_eq_true.mp residue_count_check tail (List.mem_range.mpr tailLt))
  have lower : (4 : ℝ) * ((tail : ℝ) + 1) - 15 ≤ 15 * (residuesBelow (tail + 1) : ℝ) := by
    exact_mod_cast bounds.1
  have upper : (15 : ℝ) * (residuesBelow (tail + 1) : ℝ) ≤ 4 * (tail : ℝ) + 15 := by
    exact_mod_cast bounds.2
  have countDecomposition : residuesBelow (⌊x⌋₊ + 1) = 8 * full + residuesBelow (tail + 1) := by
    rw [← decomposition, add_assoc, residuesBelow_add_periods]
  rw [coprimeCount_eq_prefix, countDecomposition]
  push_cast
  exact abs_le.mpr ⟨by linarith [Nat.lt_floor_add_one x], by linarith [Nat.floor_le nonnegative]⟩

private theorem coprimeCount_mono : Monotone tailThirtyCount := by
  intro x y ordered
  unfold tailThirtyCount
  apply sum_le_sum_of_subset_of_nonneg
  · intro n inLeft
    exact mem_Icc.mpr ⟨(mem_Icc.mp inLeft).1, (mem_Icc.mp inLeft).2.trans (Nat.floor_mono ordered)⟩
  · intro n _ _
    split_ifs <;> norm_num

private theorem coprimeHarmonic_difference {x y : ℝ} (ordered : x ≤ y) :
    (∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊y⌋₊, tailThirtyHarmonicCoefficient n) =
      tailThirtyHarmonic y - tailThirtyHarmonic x := by
  have floorOrder := Nat.floor_mono ordered
  have separate : Disjoint (Finset.Icc 1 ⌊x⌋₊) (Finset.Ioc ⌊x⌋₊ ⌊y⌋₊) := by
    rw [Finset.disjoint_left]
    intro n first second
    exact (not_lt_of_ge (mem_Icc.mp first).2) (mem_Ioc.mp second).1
  have partition : Finset.Icc 1 ⌊x⌋₊ ∪ Finset.Ioc ⌊x⌋₊ ⌊y⌋₊ = Finset.Icc 1 ⌊y⌋₊ := by
    apply Finset.ext
    intro n
    rw [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc, Finset.mem_Icc]
    omega
  simp only [tailThirtyHarmonic]
  rw [← partition, sum_union separate]
  ring

private def inverseSquare (x : ℝ) : ℝ := (x ^ 2)⁻¹

private theorem inverseSquare_continuousOn {x y : ℝ} (positive : 0 < x) :
    ContinuousOn inverseSquare (Set.Icc x y) := by
  intro t ht
  have tPositive := positive.trans_le ht.1
  apply ContinuousAt.continuousWithinAt
  unfold inverseSquare
  fun_prop (disch := positivity)

private theorem harmonicWeight_hasDerivAt {t : ℝ} (positive : 0 < t) :
    HasDerivAt (fun v : ℝ => v⁻¹) (-inverseSquare t) t := by
  simpa [inverseSquare, div_eq_mul_inv] using (hasDerivAt_id' t).fun_inv positive.ne'

private theorem coprimeHarmonic_abel {x y : ℝ} (positive : 0 < x) (ordered : x ≤ y) :
    tailThirtyHarmonic y - tailThirtyHarmonic x =
      y⁻¹ * tailThirtyCount y - x⁻¹ * tailThirtyCount x +
        ∫ t in x..y, inverseSquare t * tailThirtyCount t := by
  let coefficient (n : ℕ) : ℝ := if n.Coprime 30 then 1 else 0
  have derivative (t : ℝ) (ht : t ∈ Set.Icc x y) := harmonicWeight_hasDerivAt (positive.trans_le ht.1)
  have integrable : IntegrableOn (deriv fun t : ℝ => t⁻¹) (Set.Icc x y) := by
    apply ContinuousOn.integrableOn_Icc
    apply (inverseSquare_continuousOn (y := y) positive).neg.congr
    intro t ht
    exact (derivative t ht).deriv
  have summation := sum_mul_eq_sub_sub_integral_mul coefficient (f := fun t : ℝ => t⁻¹)
    positive.le ordered (fun t ht => (derivative t ht).differentiableAt) integrable
  change (∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊y⌋₊, (n : ℝ)⁻¹ * coefficient n) =
    y⁻¹ * tailThirtyCount y - x⁻¹ * tailThirtyCount x -
      ∫ t in Set.Ioc x y, deriv (fun v : ℝ => v⁻¹) t * tailThirtyCount t at summation
  have sumWeight : (∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊y⌋₊, (n : ℝ)⁻¹ * coefficient n) =
      ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊y⌋₊, tailThirtyHarmonicCoefficient n := by
    apply sum_congr rfl
    intro n _
    by_cases h : n.Coprime 30 <;> simp [coefficient, h, tailThirtyHarmonicCoefficient]
  rw [sumWeight, coprimeHarmonic_difference ordered] at summation
  rw [summation, intervalIntegral.integral_of_le ordered, ← sub_neg_eq_add, ← integral_neg]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioc
  intro t ht
  change deriv (fun v : ℝ => v⁻¹) t * tailThirtyCount t =
    -(inverseSquare t * tailThirtyCount t)
  rw [(derivative t ⟨ht.1.le, ht.2⟩).deriv, neg_mul]

private theorem inverseSquare_integral {x y : ℝ} (positive : 0 < x) (ordered : x ≤ y) :
    (∫ t in x..y, inverseSquare t) = x⁻¹ - y⁻¹ := by
  have derivative (t : ℝ) (member : t ∈ Set.Icc x y) :
      HasDerivAt (fun v : ℝ => -(v⁻¹)) (inverseSquare t) t := by
    simpa only [neg_neg] using (harmonicWeight_hasDerivAt (positive.trans_le member.1)).fun_neg
  calc
    _ = -(y⁻¹) - (-(x⁻¹)) := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := fun v : ℝ => -(v⁻¹)) ordered
      · intro t ht
        exact (derivative t ht).continuousAt.continuousWithinAt
      · intro t ht
        exact derivative t ⟨ht.1.le, ht.2.le⟩
      · exact (inverseSquare_continuousOn positive).intervalIntegrable_of_Icc ordered
    _ = _ := by ring

private theorem log_baseline_integral {x y : ℝ} (positive : 0 < x) (ordered : x ≤ y) :
    (∫ t in x..y, inverseSquare t * ((4 / 15 : ℝ) * t)) =
      (4 / 15) * Real.log y - (4 / 15) * Real.log x := by
  have derivative (t : ℝ) (ht : t ∈ Set.Icc x y) :
      HasDerivAt (fun v => (4 / 15 : ℝ) * Real.log v) (inverseSquare t * ((4 / 15 : ℝ) * t)) t := by
    have tPositive := positive.trans_le ht.1
    have value : (4 / 15 : ℝ) * t⁻¹ = inverseSquare t * ((4 / 15 : ℝ) * t) := by
      unfold inverseSquare
      field_simp [tPositive.ne']
    rw [← value]
    exact (Real.hasDerivAt_log tPositive.ne').const_mul (4 / 15)
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ordered
  · intro t ht
    exact (derivative t ht).continuousAt.continuousWithinAt
  · intro t ht
    exact derivative t ⟨ht.1.le, ht.2.le⟩
  · exact ((inverseSquare_continuousOn positive).mul
      (continuous_id.const_mul (4 / 15 : ℝ)).continuousOn).intervalIntegrable_of_Icc ordered

private def coprimeCountDefect (x : ℝ) : ℝ :=
  tailThirtyCount x - (4 / 15) * x

private def coprimeHarmonicDefect (x : ℝ) : ℝ :=
  tailThirtyHarmonic x - (4 / 15) * Real.log x

private theorem coprimeCountDefect_integrable {x y : ℝ} (positive : 0 < x) (ordered : x ≤ y) :
    IntervalIntegrable (fun t => inverseSquare t * coprimeCountDefect t) volume x y := by
  have square : ContinuousOn inverseSquare (Set.uIcc x y) :=
    Set.uIcc_of_le ordered ▸ inverseSquare_continuousOn positive
  have count := coprimeCount_mono.intervalIntegrable (μ := volume) (a := x) (b := y)
  have linear := (continuous_id.const_mul (4 / 15 : ℝ)).intervalIntegrable (μ := volume) x y
  exact (count.sub linear).continuousOn_mul square

private theorem coprimeHarmonicDefect_abel {x y : ℝ} (positive : 0 < x) (ordered : x ≤ y) :
    coprimeHarmonicDefect y - coprimeHarmonicDefect x =
      y⁻¹ * coprimeCountDefect y - x⁻¹ * coprimeCountDefect x +
        ∫ t in x..y, inverseSquare t * coprimeCountDefect t := by
  have square : ContinuousOn inverseSquare (Set.uIcc x y) :=
    Set.uIcc_of_le ordered ▸ inverseSquare_continuousOn positive
  have count := (coprimeCount_mono.intervalIntegrable (μ := volume) (a := x) (b := y)).continuousOn_mul square
  have linear : IntervalIntegrable (fun t => inverseSquare t * ((4 / 15 : ℝ) * t)) volume x y :=
    ((continuous_id.const_mul (4 / 15 : ℝ)).intervalIntegrable (μ := volume) x y).continuousOn_mul square
  have splitIntegral : (∫ t in x..y, inverseSquare t * coprimeCountDefect t) =
      (∫ t in x..y, inverseSquare t * tailThirtyCount t) -
        ∫ t in x..y, inverseSquare t * ((4 / 15 : ℝ) * t) := by
    rw [← intervalIntegral.integral_sub count linear]
    apply intervalIntegral.integral_congr
    intro t _
    exact mul_sub _ _ _
  have rightPositive := positive.trans_le ordered
  have cancelRight : y⁻¹ * ((4 / 15 : ℝ) * y) = 4 / 15 := by field_simp [rightPositive.ne']
  have cancelLeft : x⁻¹ * ((4 / 15 : ℝ) * x) = 4 / 15 := by field_simp [positive.ne']
  have summation := coprimeHarmonic_abel positive ordered
  rw [coprimeHarmonicDefect, coprimeHarmonicDefect, splitIntegral, log_baseline_integral positive ordered]
  simp only [coprimeCountDefect, mul_sub, cancelRight, cancelLeft]
  linarith

private theorem coprimeHarmonicDefect_oscillation {x y : ℝ} (positive : 0 < x) (ordered : x ≤ y) :
    |coprimeHarmonicDefect y - coprimeHarmonicDefect x| ≤ 2 / x := by
  have countBound {t : ℝ} (nonnegative : 0 ≤ t) :
      -(1 : ℝ) ≤ coprimeCountDefect t ∧ coprimeCountDefect t ≤ 1 :=
    abs_le.mp (tailThirtyCount_error nonnegative)
  have square : IntervalIntegrable inverseSquare volume x y :=
    (inverseSquare_continuousOn positive).intervalIntegrable_of_Icc ordered
  have countIntegrable := coprimeCountDefect_integrable positive ordered
  have lower := intervalIntegral.integral_mono_on ordered
    (square.mul_const (-(1 : ℝ))) countIntegrable (fun t ht =>
      mul_le_mul_of_nonneg_left (countBound (positive.le.trans ht.1)).1 (by unfold inverseSquare; positivity))
  have upper := intervalIntegral.integral_mono_on ordered countIntegrable
    (square.mul_const (1 : ℝ)) (fun t ht =>
      mul_le_mul_of_nonneg_left (countBound (positive.le.trans ht.1)).2 (by unfold inverseSquare; positivity))
  rw [intervalIntegral.integral_mul_const, inverseSquare_integral positive ordered] at lower upper
  have left := countBound positive.le
  have right := countBound (positive.le.trans ordered)
  have leftInv : 0 ≤ x⁻¹ := inv_nonneg.mpr positive.le
  have rightInv : 0 ≤ y⁻¹ := inv_nonneg.mpr (positive.le.trans ordered)
  have fee : (2 : ℝ) / x = 2 * (1) * x⁻¹ := by
    field_simp [positive.ne']
  rw [coprimeHarmonicDefect_abel positive ordered, fee]
  apply abs_le.mpr
  constructor <;> linarith [mul_le_mul_of_nonneg_left left.1 leftInv,
    mul_le_mul_of_nonneg_left left.2 leftInv, mul_le_mul_of_nonneg_left right.1 rightInv,
    mul_le_mul_of_nonneg_left right.2 rightInv]

private def wheelFiniteHarmonic (n : ℕ) : ℚ :=
  ∑ j ∈ Finset.Icc 1 n, if j.Coprime 30 then (j : ℚ)⁻¹ else 0

private theorem wheelFiniteHarmonic_cast (bound : ℝ) :
    (wheelFiniteHarmonic ⌊bound⌋₊ : ℝ) = tailThirtyHarmonic bound := by
  unfold wheelFiniteHarmonic tailThirtyHarmonic
  rw [Rat.cast_sum]
  apply sum_congr rfl
  intro j _
  by_cases unit : j.Coprime 30
  · simp only [tailThirtyHarmonicCoefficient, if_pos unit, Rat.cast_inv, Rat.cast_natCast]
  · simp only [tailThirtyHarmonicCoefficient, if_neg unit, Rat.cast_zero]

set_option maxRecDepth 20000 in
private theorem wheelThirty_small_certificate : ∀ n : Fin 31, 7 ≤ n.val →
    wheelFiniteHarmonic n.val - 1 ≤ 21 / 100 + (4 / 15) * (ordinaryRationalLogStep n.val 7 8).1 := by
  decide +kernel

private theorem wheelThirty_at_thirty_certificate :
    wheelFiniteHarmonic 30 - 1 ≤ 14 / 100 + (4 / 15) * (ordinaryRationalLogStep 30 7 8).1 := by
  decide +kernel

private theorem wheelThirty_finite_bound {bound : ℝ} (large : (7 : ℝ) ≤ bound) (fee : ℚ)
    (certificate : wheelFiniteHarmonic ⌊bound⌋₊ - 1 ≤
      fee + (4 / 15) * (ordinaryRationalLogStep ⌊bound⌋₊ 7 8).1) :
    tailThirtyHarmonic bound - 1 ≤ (fee : ℝ) + (4 / 15) * log (bound / 7) := by
  have floorLower : 7 ≤ ⌊bound⌋₊ := Nat.le_floor (by exact_mod_cast large)
  have logBound := (ordinaryRationalLogStep_sound (numerator := ⌊bound⌋₊) (denominator := 7)
    (by decide) floorLower 8).1
  have endpoint : log ((⌊bound⌋₊ : ℝ) / 7) ≤ log (bound / 7) :=
    log_le_log (div_pos (Nat.cast_pos.mpr ((by decide : 0 < (7 : ℕ)).trans_le floorLower)) (by norm_num))
      (div_le_div_of_nonneg_right (Nat.floor_le (by linarith only [large])) (by norm_num))
  have casted := (Rat.cast_le (K := ℝ)).mpr certificate
  push_cast at casted
  rw [wheelFiniteHarmonic_cast] at casted
  exact casted.trans (add_le_add_right (mul_le_mul_of_nonneg_left (logBound.trans endpoint) (by norm_num)) _)

/-- The reciprocal mass on the ordinary wheel, with the unit index
excluded, has a uniform small additive remainder. -/
theorem sprintTailOrdinaryWheelHarmonic_le {bound : ℝ} (large : 7 ≤ bound) :
    tailThirtyHarmonic bound - 1 ≤ 0.21 + (4 / 15) * log (bound / 7) := by
  by_cases small : bound ≤ 30
  · have indexUpper : ⌊bound⌋₊ < 31 := (Nat.floor_lt (by linarith only [large])).mpr (by
      change bound < (31 : ℝ)
      linarith only [small])
    have indexLower : 7 ≤ ⌊bound⌋₊ := Nat.le_floor (by exact_mod_cast large)
    have certificate := wheelThirty_small_certificate ⟨⌊bound⌋₊,indexUpper⟩ indexLower
    have exact := wheelThirty_finite_bound large (21 / 100) certificate
    norm_num at exact ⊢
    exact exact
  have next : (30 : ℝ) ≤ bound := (lt_of_not_ge small).le
  have anchorCertificate : wheelFiniteHarmonic ⌊(30 : ℝ)⌋₊ - 1 ≤
      (14 / 100 : ℚ) + (4 / 15) * (ordinaryRationalLogStep ⌊(30 : ℝ)⌋₊ 7 8).1 := by
    rw [show ⌊(30 : ℝ)⌋₊ = 30 by norm_num]
    exact wheelThirty_at_thirty_certificate
  have anchor := wheelThirty_finite_bound (bound := 30) (by norm_num) (14 / 100) anchorCertificate
  have residue := (abs_le.mp (coprimeHarmonicDefect_oscillation (x := 30) (by norm_num) next)).2
  unfold coprimeHarmonicDefect at residue
  rw [log_div (by norm_num : (30 : ℝ) ≠ 0) (by norm_num : (7 : ℝ) ≠ 0)] at anchor
  rw [log_div (show bound ≠ 0 by linarith only [large]) (by norm_num : (7 : ℝ) ≠ 0)]
  norm_num at anchor
  linarith only [anchor, residue]

#print axioms sprintTailOrdinaryWheelHarmonic_le

end

end UnifiedSievePilot


