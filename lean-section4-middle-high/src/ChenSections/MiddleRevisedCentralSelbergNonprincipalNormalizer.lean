import ChenSections.MiddleRevisedCentralSelbergNonprincipalConstant

namespace ChenSections.MiddleRevised

open Real

noncomputable section

theorem upperSwitchEulerCorrection_le_frozen {anchor length : ℝ} (anchorLower : 90 ≤ anchor)
    (ordered : anchor ≤ length) : upperSwitchEulerCorrection length ≤ upperSwitchEulerCorrection anchor := by
  have plain : exp ((3 / 32) * anchor) ≤ exp ((3 / 32) * length) := exp_le_exp.mpr (by linarith)
  have soft : exp ((3 / 32) * anchor - 1 / 80) ≤ exp ((3 / 32) * length - 1 / 80) := exp_le_exp.mpr (by linarith)
  have plainPositive : 0 < exp ((3 / 32) * anchor) - 2 := by
    have := add_one_le_exp ((3 / 32) * anchor)
    linarith
  have softPositive : 1 < exp ((3 / 32) * anchor - 1 / 80) - 2 := by
    have := add_one_le_exp ((3 / 32) * anchor - 1 / 80)
    linarith
  have numerator : exp (1 / ((3 / 32) * (exp ((3 / 32) * length) - 2))) ≤
      exp (1 / ((3 / 32) * (exp ((3 / 32) * anchor) - 2))) := by
    apply exp_le_exp.mpr
    exact one_div_le_one_div_of_le (mul_pos (by norm_num) plainPositive)
      (mul_le_mul_of_nonneg_left (sub_le_sub_right plain 2) (by norm_num))
  have denominator : 1 - 1 / (exp ((3 / 32) * anchor - 1 / 80) - 2) ≤
      1 - 1 / (exp ((3 / 32) * length - 1 / 80) - 2) :=
    sub_le_sub_left (one_div_le_one_div_of_le (zero_lt_one.trans softPositive) (sub_le_sub_right soft 2)) 1
  have denominatorPositive : 0 < 1 - 1 / (exp ((3 / 32) * anchor - 1 / 80) - 2) :=
    sub_pos.mpr ((div_lt_one (zero_lt_one.trans softPositive)).mpr softPositive)
  unfold upperSwitchEulerCorrection
  exact div_le_div₀ (exp_pos _).le numerator (sq_pos_of_pos denominatorPositive)
    (pow_le_pow_left₀ denominatorPositive.le denominator 2)

theorem upperSwitchEulerError_le_frozen {anchor length : ℝ} (anchorLower : 90 ≤ anchor)
    (ordered : anchor ≤ length) : upperSwitchEulerError length ≤ upperSwitchEulerError anchor := by
  unfold upperSwitchEulerError
  apply max_le_max _ le_rfl
  exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) (by norm_num))
    (by linarith) (by linarith)

/-- The physical factor common to both conductor ranges, in units of `(N/6) V_N(z)`. -/
theorem upperSwitchSelbergNonprincipalNormalized_le {N : ℕ} {anchor : ℝ}
    (anchorLower : 90 ≤ anchor) (ordered : anchor ≤ log (N : ℝ))
    (volumeEstimate : UpperSwitchSelbergVolumeEstimate (log (N : ℝ)))
    (denominatorEstimate : UpperSwitchSelbergG7Estimate (log (N : ℝ))) :
    let length := log (N : ℝ)
    let level := upperSwitchSelbergLevel length
    (8 * upperSwitchSelbergHeadDensity N) * (length * upperSwitchSelbergCompensation length) * sqrt (N : ℝ) /
      (upperSwitchSelbergDenominator N level ^ 2 *
        ((N : ℝ) / 6 * upperSwitchSelbergVolume N (upperSwitchSelbergCutoff length))) ≤
      362 * (3 / 32) * length ^ 2 * exp (-length / 2) * upperSwitchSelbergLargeCorrection N 7 *
        upperSwitchEulerCorrection anchor / ((1 - upperSwitchEulerError anchor) * (log level + 2.535) ^ 2) := by
  let length := log (N : ℝ)
  let cutoff := upperSwitchSelbergCutoff length
  let level := upperSwitchSelbergLevel length
  let referenceVolume := upperSwitchSelbergVolume 1 cutoff
  let physicalVolume := upperSwitchSelbergVolume N cutoff
  let referenceDenominator := upperSwitchSelbergDenominator 1 level
  let physicalDenominator := upperSwitchSelbergDenominator N level
  let eulerTail := exp (1 / ((3 / 32) * (cutoff - 2)))
  let eulerConstant := UpperProduct.infiniteTwinProduct
  let shift := (19 / 80) * length - 1.465
  have lengthLower := anchorLower.trans ordered
  have lengthPositive : 0 < length := by linarith
  have NPositive : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at lengthLower)
  have NReal : 0 < (N : ℝ) := Nat.cast_pos.mpr NPositive
  have cutoffLower : 7 ≤ cutoff := upperSwitchSelbergCutoff_ge_seven lengthLower
  have levelLower : 1 ≤ level := (by norm_num : (1 : ℝ) ≤ 7).trans (upperSwitchSelbergLevel_ge_seven lengthLower)
  have physicalDenominatorPositive : 0 < physicalDenominator := upperSwitchSelbergDenominator_pos levelLower
  have referenceDenominatorPositive : 0 < referenceDenominator := upperSwitchSelbergDenominator_pos levelLower
  have referenceVolumePositive : 0 < referenceVolume := upperSwitchSelbergVolume_pos 1 cutoff
  have physicalVolumePositive : 0 < physicalVolume := upperSwitchSelbergVolume_pos N cutoff
  have eulerPositive : 0 < eulerConstant := Manuscript.oddPrime_product_pos
  have lengthErrorPositive : 0 < 1 - upperSwitchEulerError length := by linarith [upperSwitchEulerError_le lengthLower]
  have anchorErrorPositive : 0 < 1 - upperSwitchEulerError anchor := by linarith [upperSwitchEulerError_le anchorLower]
  have shiftPositive : 0 < shift := by unfold shift; linarith
  have correctionNonnegative := (upperSwitchEulerCorrection_bounds anchorLower).1
  have conductorPositive := upperSwitchSelbergLargeCorrection_pos N 7
  have compensationNonnegative := upperSwitchSelbergCompensation_nonneg length
  have reciprocalBound : 1 / physicalDenominator ≤ upperSwitchSelbergLargeCorrection N 7 / referenceDenominator := by
    apply (div_le_div_iff₀ physicalDenominatorPositive referenceDenominatorPositive).mpr
    simpa only [one_mul] using upperSwitchSelbergDenominator_le_KN NPositive.ne' level
  have removal : upperSwitchSelbergHeadDensity N / (physicalVolume * physicalDenominator ^ 2) ≤
      (5 / 16) * eulerTail * upperSwitchSelbergLargeCorrection N 7 / (referenceVolume * referenceDenominator ^ 2) := by
    have first : upperSwitchSelbergHeadDensity N / (physicalVolume * physicalDenominator) ≤
        (5 / 16) * eulerTail / (referenceVolume * referenceDenominator) := by
      refine (upperSwitchSelbergEulerRemoval NPositive.ne' cutoffLower levelLower).trans ?_
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (upperSwitchSelbergLargeCorrection_le lengthLower) (by norm_num)) (by positivity)
    calc
      _ = (upperSwitchSelbergHeadDensity N / (physicalVolume * physicalDenominator)) * (1 / physicalDenominator) := by
        simp only [div_eq_mul_inv, mul_inv_rev, ← inv_pow]; ring
      _ ≤ ((5 / 16) * eulerTail / (referenceVolume * referenceDenominator)) *
          (upperSwitchSelbergLargeCorrection N 7 / referenceDenominator) :=
        mul_le_mul first reciprocalBound (by positivity) (by unfold eulerTail; positivity)
      _ = _ := by simp only [div_eq_mul_inv, mul_inv_rev, ← inv_pow]; ring
  let lowerVolume := 2 * exp (-eulerMascheroniConstant) * eulerConstant * (1 - upperSwitchEulerError length) /
    ((3 / 32) * length)
  let lowerDenominator := (5 / (32 * eulerConstant)) * shift
  have lowerVolumePositive : 0 < lowerVolume := by unfold lowerVolume; positivity
  have lowerDenominatorPositive : 0 < lowerDenominator := by unfold lowerDenominator; positivity
  have volumeBound : lowerVolume ≤ referenceVolume := by
    apply (div_le_iff₀ (by positivity : 0 < (3 / 32) * length)).mpr
    rw [mul_comm referenceVolume]
    exact volumeEstimate
  have denomBound : lowerDenominator ≤ referenceDenominator := denominatorEstimate
  have denomProduct : lowerVolume * lowerDenominator ^ 2 ≤ referenceVolume * referenceDenominator ^ 2 :=
    mul_le_mul volumeBound (pow_le_pow_left₀ lowerDenominatorPositive.le denomBound 2) (sq_nonneg _)
      referenceVolumePositive.le
  have removalBound := removal.trans (div_le_div_of_nonneg_left
    (show 0 ≤ (5 / 16) * eulerTail * upperSwitchSelbergLargeCorrection N 7 by unfold eulerTail; positivity)
    (mul_pos lowerVolumePositive (sq_pos_of_pos lowerDenominatorPositive)) denomProduct)
  have rootRatio : sqrt (N : ℝ) / ((N : ℝ) / 6) = 6 * exp (-length / 2) := by
    have squareRoot : sqrt (N : ℝ) = exp (length / 2) := by
      rw [sqrt_eq_rpow, rpow_def_of_pos NReal]
      congr 1
      unfold length
      ring
    rw [squareRoot, show (N : ℝ) = exp length from (exp_log NReal).symm, div_div_eq_mul_div,
      mul_comm (exp (length / 2)) 6, mul_div_assoc, ← exp_sub]
    congr 2
    ring
  have eulerCorrection : upperSwitchSelbergCompensation length * eulerTail = upperSwitchEulerCorrection length := by
    unfold eulerTail upperSwitchSelbergCompensation upperSwitchSelbergShortCutoff cutoff upperSwitchSelbergCutoff
      upperSwitchEulerCorrection
    ring
  have correctionRatio : upperSwitchEulerCorrection length / (1 - upperSwitchEulerError length) ≤
      upperSwitchEulerCorrection anchor / (1 - upperSwitchEulerError anchor) :=
    div_le_div₀ correctionNonnegative (upperSwitchEulerCorrection_le_frozen anchorLower ordered) anchorErrorPositive
      (sub_le_sub_left (upperSwitchEulerError_le_frozen anchorLower ordered) 1)
  have ratioNonnegative : 0 ≤ upperSwitchEulerCorrection length / (1 - upperSwitchEulerError length) :=
    div_nonneg (upperSwitchEulerCorrection_bounds lengthLower).1 lengthErrorPositive.le
  change _ ≤ 362 * (3 / 32) * length ^ 2 * exp (-length / 2) * upperSwitchSelbergLargeCorrection N 7 *
    upperSwitchEulerCorrection anchor / ((1 - upperSwitchEulerError anchor) * (log level + 2.535) ^ 2)
  calc
    _ = (8 * length * upperSwitchSelbergCompensation length * (sqrt (N : ℝ) / ((N : ℝ) / 6))) *
        (upperSwitchSelbergHeadDensity N / (physicalVolume * physicalDenominator ^ 2)) := by
      simp only [div_eq_mul_inv, mul_inv_rev]; ring
    _ ≤ (8 * length * upperSwitchSelbergCompensation length * (sqrt (N : ℝ) / ((N : ℝ) / 6))) *
        ((5 / 16) * eulerTail * upperSwitchSelbergLargeCorrection N 7 / (lowerVolume * lowerDenominator ^ 2)) :=
      mul_le_mul_of_nonneg_left removalBound (by positivity)
    _ = ((1536 / 5) * exp eulerMascheroniConstant * eulerConstant) *
        ((3 / 32) * length ^ 2 * exp (-length / 2) * upperSwitchSelbergLargeCorrection N 7 / shift ^ 2) *
          (upperSwitchEulerCorrection length / (1 - upperSwitchEulerError length)) := by
      rw [rootRatio]
      calc
        _ = (8 * length * (6 * exp (-length / 2)) * ((5 / 16) * upperSwitchSelbergLargeCorrection N 7 /
            (lowerVolume * lowerDenominator ^ 2))) * (upperSwitchSelbergCompensation length * eulerTail) := by ring
        _ = _ := by
          rw [eulerCorrection]
          unfold lowerVolume lowerDenominator
          rw [exp_neg eulerMascheroniConstant]
          field_simp [eulerPositive.ne', lengthPositive.ne', shiftPositive.ne', lengthErrorPositive.ne',
            (exp_pos eulerMascheroniConstant).ne']
          ring
    _ ≤ 362 * ((3 / 32) * length ^ 2 * exp (-length / 2) * upperSwitchSelbergLargeCorrection N 7 / shift ^ 2) *
        (upperSwitchEulerCorrection anchor / (1 - upperSwitchEulerError anchor)) :=
      mul_le_mul (mul_le_mul_of_nonneg_right upperSwitchSelbergNonprincipalConstant_le (by positivity))
        correctionRatio ratioNonnegative (by positivity)
    _ = _ := by
      rw [show log level + 2.535 = shift by unfold level shift upperSwitchSelbergLevel; rw [log_exp]; ring]
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring

#print axioms upperSwitchSelbergNonprincipalNormalized_le

end

end ChenSections.MiddleRevised
