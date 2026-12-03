import SprintCentralAbelRosser
import SprintTailClassicalRosser
import ChenTheorem.Lemma9.LinearSieve.InitialConstantCalibration
import ChenSections.EulerGamma

namespace UnifiedSievePilot

open Real ChenSections Chen.LinearSieve

/-- At the last ordinary low mark, the exact first-rejection numerator is
at most the calibrated classical upper sieve evaluated at 34/15. -/
theorem centralRosserMarkedNumerator_right_le {cutoff : ℝ} (positive : 0 < cutoff) :
    centralRosserMarkedNumerator cutoff (21 / 80) ≤ 1.572 := by
  have level : ((19 / 40 : ℝ) - 21 / 80) / (3 / 32) = 34 / 15 := by norm_num
  unfold centralRosserMarkedNumerator
  rw [level]
  have gap := continuousFirstRejectionMass_upper_linearSieve (level := (34 / 15 : ℝ))
    positive (by norm_num)
  rw [upperLinearSieveFunction_initial_calibrated (34 / 15) (by norm_num) (by norm_num)] at gap
  have upper : (2 * exp eulerMascheroniConstant) / (34 / 15) ≤ (1.572 : ℝ) := by
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 34 / 15)).mpr
    linarith only [EulerGamma.exp_gamma_bounds.2]
  linarith only [gap, upper]

/-- Retain the stronger full-window estimate while charging the variation
of the marked numerator at the uniformly valid suffix price. -/
theorem centralRosserMarkedAbelFee_le {cutoff totalError suffixError : ℝ}
    (positive : 0 < cutoff) (suffixNonnegative : 0 ≤ suffixError)
    (totalLeSuffix : totalError ≤ suffixError) :
    centralRosserMarkedNumerator cutoff (3 / 32) * totalError +
      (centralRosserMarkedNumerator cutoff (21 / 80) -
        centralRosserMarkedNumerator cutoff (3 / 32)) * suffixError ≤
      totalError + 0.572 * suffixError := by
  have high := mul_le_mul_of_nonneg_right (centralRosserMarkedNumerator_right_le positive)
    suffixNonnegative
  have low := mul_le_mul_of_nonpos_right (centralRosserMarkedNumerator_atLeastOne cutoff (3 / 32))
    (sub_nonpos.mpr totalLeSuffix)
  have relation :
      centralRosserMarkedNumerator cutoff (3 / 32) * totalError +
        (centralRosserMarkedNumerator cutoff (21 / 80) -
          centralRosserMarkedNumerator cutoff (3 / 32)) * suffixError =
      centralRosserMarkedNumerator cutoff (3 / 32) * (totalError - suffixError) +
        centralRosserMarkedNumerator cutoff (21 / 80) * suffixError := by ring
  rw [relation]
  linarith only [high, low]

#print axioms centralRosserMarkedNumerator_right_le
#print axioms centralRosserMarkedAbelFee_le

end UnifiedSievePilot
