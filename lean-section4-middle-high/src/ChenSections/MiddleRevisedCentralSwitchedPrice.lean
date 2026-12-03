import ChenSections.MiddleRevisedPrincipalNormalizer
import ChenSections.MiddleRevisedCentralMargin
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

open Real Set ChenSections.LowerRowProof ChenSections.SectionFour.Directed

namespace ChenSections.MiddleRevised

noncomputable section

/-- The uncorrected principal price from the frozen R009 upper radial lemma. -/
def centralSwitchedPrincipalPrice (length : ℝ) : ℝ :=
  upperSwitchPrincipalNormalizer length * (0.27629 - 1.345 / length) + (10 : ℝ)⁻¹ ^ 58

/-- The low and high conductor envelopes on the row frozen at 90. -/
def centralSwitchedFrequencyPrice (length : ℝ) : ℝ :=
  0.002331662 * exp (-0.105 * (length - 90)) +
    0.006764049 * exp (-0.020 * (length - 90))

def centralSwitchedAnalyticPrice (length : ℝ) : ℝ :=
  centralSwitchedPrincipalPrice length + centralSwitchedFrequencyPrice length

private def expEnclosure {x : ℝ} (input : Bound x) : Bound (exp x) :=
  let rounded := roundAt input 22
  let lower := expRational rounded.lo
  let upper := expRational rounded.hi
  { lo := lower.lo
    hi := upper.hi
    valid := rounded.valid && (lower.valid && upper.valid)
    sound proof := by
      obtain ⟨inputValid, endpointValid⟩ := Bool.and_eq_true_iff.mp proof
      obtain ⟨lowerValid, upperValid⟩ := Bool.and_eq_true_iff.mp endpointValid
      exact ⟨(lower.sound lowerValid).1.trans (exp_le_exp.mpr (rounded.sound inputValid).1),
        (exp_le_exp.mpr (rounded.sound inputValid).2).trans (upper.sound upperValid).2⟩ }

private def centralSwitchedPrincipalEnclosure (length : ℚ) (nonzero : (length : ℝ) ≠ 0) :
    Bound (centralSwitchedPrincipalPrice (length : ℝ)) :=
  let exponent : ℚ := (3 / 32) * length
  let physicalGate := expRational exponent
  let softenedGate := expRational (exponent - 1 / 80)
  let correctionNumerator := expEnclosure
    (((Bound.exact (3 / 32)).mul (physicalGate.sub (Bound.exact 2))).invPos)
  let denominatorFactor := (Bound.exact 1).sub ((softenedGate.sub (Bound.exact 2)).invPos)
  let correction := correctionNumerator.divPos (denominatorFactor.mul denominatorFactor)
  let discrepancy := maxBound (expTimes (2 / exponent) (-exponent / 2)) (Bound.exact 0.000222)
  let normalization := ((Bound.exact 1).sub discrepancy).mul (Bound.exact ((19 / 80) * length - 1.465))
  let numerator := (Bound.exact (1.78108 * (3 / 32) * (0.27629 * length - 1.345))).mul correction
  ((numerator.divPos normalization).add (Bound.exact ((1 / 10) ^ 58))).transport (by
    unfold centralSwitchedPrincipalPrice upperSwitchPrincipalNormalizer upperSwitchEulerCorrection
      upperSwitchEulerError
    dsimp [exponent, correction, correctionNumerator, denominatorFactor, physicalGate, softenedGate,
      discrepancy, normalization, numerator]
    push_cast
    rw [show (2 / ((3 / 32) * (length : ℝ))) * exp (-((3 / 32) * (length : ℝ)) / 2) =
        2 * exp (-((3 / 32) * (length : ℝ)) / 2) / ((3 / 32) * (length : ℝ)) by ring]
    simp only [one_div, pow_two]
    ring_nf
    field_simp [nonzero] <;> ring)

private def centralSwitchedAnalyticEnclosure (length : ℚ) (nonzero : (length : ℝ) ≠ 0) :
    Bound (centralSwitchedAnalyticPrice (length : ℝ)) :=
  let low := expTimes 0.002331662 (-0.105 * (length - 90))
  let high := expTimes 0.006764049 (-0.020 * (length - 90))
  ((centralSwitchedPrincipalEnclosure length nonzero).add (low.add high)).transport (by
    unfold centralSwitchedAnalyticPrice centralSwitchedFrequencyPrice
    push_cast
    rfl)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
/-- The printed switched endpoints are certified by outward rational evaluation
of the actual principal and the two conductor envelopes. -/
theorem centralSwitchedAnalyticPrice_endpoints :
    centralSwitchedAnalyticPrice 100.5 < 0.2037621721 ∧
    centralSwitchedAnalyticPrice 105 < 0.2027218061 := by
  let first := centralSwitchedAnalyticEnclosure 100.5 (by norm_num)
  let second := centralSwitchedAnalyticEnclosure 105 (by norm_num)
  have firstValid : first.valid = true := by decide +kernel
  have secondValid : second.valid = true := by decide +kernel
  have firstPrice : first.hi < (0.2037621721 : ℚ) := by decide +kernel
  have secondPrice : second.hi < (0.2027218061 : ℚ) := by decide +kernel
  constructor
  · have bound := (first.sound firstValid).2.trans_lt ((Rat.cast_lt (K := ℝ)).mpr firstPrice)
    norm_num at bound ⊢
    exact bound
  · have bound := (second.sound secondValid).2.trans_lt ((Rat.cast_lt (K := ℝ)).mpr secondPrice)
    norm_num at bound ⊢
    exact bound

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem centralLengthExtra_endpoint :
    exp (0.315 : ℝ) + exp (-0.585) ≤ 2 := by
  let enclosure := (expRational 0.315).add (expRational (-0.585))
  have valid : enclosure.valid = true := by decide +kernel
  have numeric : enclosure.hi ≤ (2 : ℚ) := by decide +kernel
  have bound := (enclosure.sound valid).2.trans ((Rat.cast_le (K := ℝ)).mpr numeric)
  norm_num at bound ⊢
  exact bound

private theorem centralLengthExtra_convex :
    ConvexOn ℝ (Icc (0 : ℝ) 15) (fun t => exp (0.021 * t) + exp (-0.039 * t)) := by
  refine ⟨convex_Icc _ _, ?_⟩
  intro x _ y _ first second firstNonnegative secondNonnegative weightSum
  have forRate (rate : ℝ) :
      exp (rate * (first * x + second * y)) ≤
        first * exp (rate * x) + second * exp (rate * y) := by
    rw [show rate * (first * x + second * y) = first * (rate * x) + second * (rate * y) by ring]
    simpa only [smul_eq_mul] using convexOn_exp.2
      (mem_univ (rate * x)) (mem_univ (rate * y)) firstNonnegative secondNonnegative weightSum
  simp only [smul_eq_mul]
  calc
    _ ≤ (first * exp (0.021 * x) + second * exp (0.021 * y)) +
        (first * exp (-0.039 * x) + second * exp (-0.039 * y)) :=
      add_le_add (forRate 0.021) (forRate (-0.039))
    _ = _ := by ring

/-- The extra half power of the decreasing length term at the frozen
anchor 90 gives the paper's additional rate 0.0105 up to length 105. -/
theorem centralLengthExtra_sqrt_le {distance : ℝ} (lower : 0 ≤ distance) (upper : distance ≤ 15) :
    sqrt ((1 + exp (-0.06 * distance)) / 2) ≤ exp (-0.0105 * distance) := by
  let second : ℝ := distance / 15
  have secondNonnegative : 0 ≤ second := by dsimp [second]; positivity
  have firstNonnegative : 0 ≤ 1 - second := by dsimp [second]; linarith
  have weighting : (1 - second) * (0 : ℝ) + second * 15 = distance := by dsimp [second]; ring
  have interpolation := centralLengthExtra_convex.2
    (show (0 : ℝ) ∈ Icc (0 : ℝ) 15 by norm_num)
    (show (15 : ℝ) ∈ Icc (0 : ℝ) 15 by norm_num)
    firstNonnegative secondNonnegative (by ring : 1 - second + second = 1)
  simp only [smul_eq_mul] at interpolation
  rw [weighting] at interpolation
  have interpolated :
      exp (0.021 * distance) + exp (-0.039 * distance) ≤
        (1 - second) * 2 + second * (exp (0.315 : ℝ) + exp (-0.585)) := by
    simpa only [mul_zero, exp_zero, one_add_one_eq_two,
      show (0.021 : ℝ) * 15 = 0.315 by norm_num,
      show (-0.039 : ℝ) * 15 = -0.585 by norm_num] using interpolation
  have reduced : exp (0.021 * distance) + exp (-0.039 * distance) ≤ 2 := by
    calc
      _ ≤ _ := interpolated
      _ ≤ (1 - second) * 2 + second * 2 :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left centralLengthExtra_endpoint secondNonnegative)
      _ = _ := by ring
  apply (Real.sqrt_le_iff).2 ⟨(exp_pos _).le, ?_⟩
  calc
    _ ≤ 1 / exp (0.021 * distance) := by
      apply (le_div_iff₀ (exp_pos _)).2
      have identity : (1 + exp (-0.06 * distance)) / 2 * exp (0.021 * distance) =
          (exp (0.021 * distance) + exp (-0.039 * distance)) / 2 := by
        have exponentProduct :
            exp (-0.06 * distance) * exp (0.021 * distance) = exp (-0.039 * distance) := by
          rw [← exp_add]
          congr 1
          ring
        rw [div_mul_eq_mul_div, add_mul, one_mul, exponentProduct]
      rw [identity]
      linarith only [reduced]
    _ = _ := by
      rw [one_div, ← exp_neg, pow_two, ← exp_add]
      congr 1
      ring

/-- Directed enclosure of the principal switched price at an exact rational length. -/
def centralSwitchedPrincipalPriceEnclosure (length : ℚ) (nonzero : (length : ℝ) ≠ 0) :
    Bound (centralSwitchedPrincipalPrice (length : ℝ)) :=
  centralSwitchedPrincipalEnclosure length nonzero

#print axioms centralSwitchedAnalyticPrice_endpoints
#print axioms centralLengthExtra_sqrt_le

end

end ChenSections.MiddleRevised
