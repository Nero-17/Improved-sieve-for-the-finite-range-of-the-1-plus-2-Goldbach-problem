import SprintCentralAbelEndpoint

namespace UnifiedSievePilot

open Real ChenSections Chen.LinearSieve

/-- The exact rational endpoint multiple used by the manuscript's low Abel
budget. -/
theorem centralRosserMarkedNumerator_right_le_paper {cutoff : ℝ} (positive : 0 < cutoff) :
    centralRosserMarkedNumerator cutoff (21 / 80) ≤
      2 * 1.78108 * (3 / 32) / (0.475 - 21 / 80) := by
  have level : ((19 / 40 : ℝ) - 21 / 80) / (3 / 32) = 34 / 15 := by norm_num
  unfold centralRosserMarkedNumerator
  rw [level]
  have gap := continuousFirstRejectionMass_upper_linearSieve (level := (34 / 15 : ℝ))
    positive (by norm_num)
  rw [upperLinearSieveFunction_initial_calibrated (34 / 15) (by norm_num) (by norm_num)] at gap
  have upper : (2 * exp eulerMascheroniConstant) / (34 / 15) ≤
      2 * 1.78108 * (3 / 32) / (0.475 - 21 / 80) := by
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 34 / 15)).2
    linarith only [EulerGamma.exp_gamma_bounds.2]
  linarith only [gap, upper]

#print axioms centralRosserMarkedNumerator_right_le_paper

end UnifiedSievePilot
