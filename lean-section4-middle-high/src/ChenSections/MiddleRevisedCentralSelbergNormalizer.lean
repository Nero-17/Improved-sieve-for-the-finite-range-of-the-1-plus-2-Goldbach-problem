import ChenSections.MiddleRevisedCentralSelbergEuler
import ChenSections.MiddleRevisedPrincipalNormalizer
import ChenSections.EulerGamma
import ChenSections.UpperProduct

namespace ChenSections.MiddleRevised

open Real

noncomputable section

/-- Compensation for the mass of Selberg indices containing the short prime. -/
def upperSwitchSelbergCompensation (length : ℝ) : ℝ :=
  1 / (1 - 1 / (upperSwitchSelbergShortCutoff length - 2)) ^ 2

theorem upperSwitchSelbergCompensation_nonneg (length : ℝ) :
    0 ≤ upperSwitchSelbergCompensation length := by
  unfold upperSwitchSelbergCompensation
  positivity

/-- The closed prime-product estimate at the physical sieve cutoff. -/
def UpperSwitchSelbergVolumeEstimate (length : ℝ) : Prop :=
  2 * exp (-eulerMascheroniConstant) * UpperProduct.infiniteTwinProduct *
      (1 - upperSwitchEulerError length) ≤
    (3 / 32) * length * upperSwitchSelbergVolume 1 (upperSwitchSelbergCutoff length)

/-- The shifted estimate for the actual squarefree denominator with head 210. -/
def UpperSwitchSelbergG7Estimate (length : ℝ) : Prop :=
  (5 / (32 * UpperProduct.infiniteTwinProduct)) * ((19 / 80) * length - 1.465) ≤
    upperSwitchSelbergDenominator 1 (upperSwitchSelbergLevel length)

/-- The local principal coefficient after compensation and division by the
sieve volume is controlled by the R009 principal normalizer. -/
theorem upperSwitchSelbergNormalizedCoefficient_le {N m : ℕ}
    (lengthLower : 90 ≤ log (N : ℝ))
    (volumeEstimate : UpperSwitchSelbergVolumeEstimate (log (N : ℝ)))
    (denominatorEstimate : UpperSwitchSelbergG7Estimate (log (N : ℝ))) :
    upperSwitchSelbergCompensation (log (N : ℝ)) *
        upperSwitchSelbergPrincipalCoefficient N (upperSwitchSelbergLevel (log (N : ℝ))) m /
        upperSwitchSelbergVolume N (upperSwitchSelbergCutoff (log (N : ℝ))) ≤
      upperSwitchPrincipalNormalizer (log (N : ℝ)) := by
  let length := log (N : ℝ)
  let cutoff := upperSwitchSelbergCutoff length
  let level := upperSwitchSelbergLevel length
  have nonzero : N ≠ 0 := by
    rintro rfl
    norm_num at lengthLower
  have cutoffLower : 7 ≤ cutoff := upperSwitchSelbergCutoff_ge_seven lengthLower
  have levelLower : 1 ≤ level := le_trans (by norm_num) (upperSwitchSelbergLevel_ge_seven lengthLower)
  have complementPositive : 0 < 1 - upperSwitchEulerError length := by
    linarith only [upperSwitchEulerError_le lengthLower]
  have logarithmPositive : 0 < (3 / 32) * length := by
    change 0 < (3 / 32) * log (N : ℝ)
    linarith only [lengthLower]
  have shiftPositive : 0 < (19 / 80) * length - 1.465 := by
    change 0 < (19 / 80) * log (N : ℝ) - 1.465
    linarith only [lengthLower]
  have twinPositive : 0 < UpperProduct.infiniteTwinProduct := Manuscript.oddPrime_product_pos
  have compensationNonnegative := upperSwitchSelbergCompensation_nonneg length
  have volumePositive := upperSwitchSelbergVolume_pos N cutoff
  have volumeBound : 2 * exp (-eulerMascheroniConstant) * UpperProduct.infiniteTwinProduct *
        (1 - upperSwitchEulerError length) / ((3 / 32) * length) ≤
      upperSwitchSelbergVolume 1 cutoff := by
    apply (div_le_iff₀ logarithmPositive).mpr
    rw [mul_comm (upperSwitchSelbergVolume 1 cutoff)]
    exact volumeEstimate
  have productBound :
      (5 / 16) * exp (-eulerMascheroniConstant) *
          ((1 - upperSwitchEulerError length) * ((19 / 80) * length - 1.465)) /
          ((3 / 32) * length) ≤
        upperSwitchSelbergVolume 1 cutoff * upperSwitchSelbergDenominator 1 level := by
    calc
      _ = (2 * exp (-eulerMascheroniConstant) * UpperProduct.infiniteTwinProduct *
          (1 - upperSwitchEulerError length) / ((3 / 32) * length)) *
            ((5 / (32 * UpperProduct.infiniteTwinProduct)) * ((19 / 80) * length - 1.465)) := by
        field_simp [logarithmPositive.ne', twinPositive.ne']
        ring
      _ ≤ _ := mul_le_mul volumeBound denominatorEstimate
        (mul_nonneg (div_nonneg (by norm_num) (by positivity)) shiftPositive.le)
        (upperSwitchSelbergVolume_pos 1 cutoff).le
  have lowerProductPositive :
      0 < (5 / 16) * exp (-eulerMascheroniConstant) *
          ((1 - upperSwitchEulerError length) * ((19 / 80) * length - 1.465)) /
          ((3 / 32) * length) :=
    div_pos (mul_pos (mul_pos (by norm_num) (exp_pos _))
      (mul_pos complementPositive shiftPositive)) logarithmPositive
  have tailEstimate := upperSwitchSelbergLargeCorrection_le lengthLower
  have headEstimate :
      upperSwitchSelbergHeadDensity N /
          (upperSwitchSelbergVolume N cutoff * upperSwitchSelbergDenominator N level) ≤
        exp eulerMascheroniConstant * ((3 / 32) * length) * exp (1 / ((3 / 32) * (cutoff - 2))) /
          ((1 - upperSwitchEulerError length) * ((19 / 80) * length - 1.465)) := by
    calc
      _ ≤ (5 / 16) * upperSwitchSelbergLargeCorrection N cutoff /
          (upperSwitchSelbergVolume 1 cutoff * upperSwitchSelbergDenominator 1 level) :=
        upperSwitchSelbergEulerRemoval nonzero cutoffLower levelLower
      _ ≤ (5 / 16) * exp (1 / ((3 / 32) * (cutoff - 2))) /
          ((5 / 16) * exp (-eulerMascheroniConstant) *
            ((1 - upperSwitchEulerError length) * ((19 / 80) * length - 1.465)) /
            ((3 / 32) * length)) := by
        exact div_le_div₀ (mul_nonneg (by norm_num) (exp_pos _).le)
          (mul_le_mul_of_nonneg_left tailEstimate (by norm_num)) lowerProductPositive productBound
      _ = _ := by
        rw [exp_neg]
        field_simp [logarithmPositive.ne', complementPositive.ne', shiftPositive.ne',
          (exp_pos eulerMascheroniConstant).ne']
  change upperSwitchSelbergCompensation length *
      upperSwitchSelbergPrincipalCoefficient N level m / upperSwitchSelbergVolume N cutoff ≤
    upperSwitchPrincipalNormalizer length
  calc
    _ ≤ upperSwitchSelbergCompensation length *
        (upperSwitchSelbergHeadDensity N / upperSwitchSelbergDenominator N level) /
        upperSwitchSelbergVolume N cutoff :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (upperSwitchSelbergPrincipalCoefficient_bounds levelLower).2
          compensationNonnegative) volumePositive.le
    _ = upperSwitchSelbergCompensation length *
        (upperSwitchSelbergHeadDensity N /
          (upperSwitchSelbergVolume N cutoff * upperSwitchSelbergDenominator N level)) := by
      rw [mul_div_assoc, div_div, mul_comm (upperSwitchSelbergDenominator N level)]
    _ ≤ upperSwitchSelbergCompensation length *
          (exp eulerMascheroniConstant * ((3 / 32) * length) *
            exp (1 / ((3 / 32) * (cutoff - 2))) /
            ((1 - upperSwitchEulerError length) * ((19 / 80) * length - 1.465))) :=
      mul_le_mul_of_nonneg_left headEstimate compensationNonnegative
    _ = exp eulerMascheroniConstant * ((3 / 32) * length) * upperSwitchEulerCorrection length /
          ((1 - upperSwitchEulerError length) * ((19 / 80) * length - 1.465)) := by
      unfold upperSwitchSelbergCompensation upperSwitchSelbergShortCutoff upperSwitchEulerCorrection cutoff
      simp only [upperSwitchSelbergCutoff, div_eq_mul_inv]
      ring
    _ ≤ _ := by
      unfold upperSwitchPrincipalNormalizer
      apply div_le_div_of_nonneg_right ?_ (mul_nonneg complementPositive.le shiftPositive.le)
      rw [show (1.78108 : ℝ) * (3 / 32) * length = 1.78108 * ((3 / 32) * length) by ring]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right EulerGamma.exp_gamma_bounds.2.le logarithmPositive.le)
        (upperSwitchEulerCorrection_bounds lengthLower).1

#print axioms upperSwitchSelbergNormalizedCoefficient_le

end

end ChenSections.MiddleRevised
