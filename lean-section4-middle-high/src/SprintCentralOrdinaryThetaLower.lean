import SprintCentralOrdinaryTheta
import SprintCentralAbelTheta

namespace UnifiedSievePilot

open Real ChenSections

open private centralAbel_psi_le_twice from SprintCentralAbelTheta

noncomputable section

/-- A lower prime-logarithm bound on the full range used by the
larger-predecessor half of the triple count. -/
theorem centralOrdinary_theta_large_lower [GeneralizedRiemannHypothesis]
    {x : ℝ} (lower : 2000 ≤ x) (upperLog : log x ≤ 27) :
    0.9 * x ≤ Chebyshev.theta x := by
  have positive : 0 < x := by linarith
  have one : 1 ≤ x := by linarith
  have sqrtLower : (40 : ℝ) ≤ sqrt x := (le_sqrt (by norm_num) positive.le).mpr (by linarith)
  have square : (sqrt x)^2 = x := sq_sqrt positive.le
  rcases le_or_gt x (10^9 : ℝ) with finite | analytic
  · have sixthLower : (10 / 3 : ℝ) ≤ x ^ ((6 : ℝ)⁻¹) := by
      have compare := rpow_le_rpow (by norm_num : (0 : ℝ) ≤ (10 / 3)^6)
        ((by norm_num : (10 / 3 : ℝ)^6 ≤ 2000).trans lower) (by norm_num : 0 ≤ (6 : ℝ)⁻¹)
      rw [← rpow_natCast, ← rpow_mul (by norm_num : (0 : ℝ) ≤ 10 / 3)] at compare
      norm_num at compare
      simpa only [one_div] using compare
    have cubePositive := rpow_pos_of_pos positive ((3 : ℝ)⁻¹)
    have cubeLarge : 8 < x ^ ((3 : ℝ)⁻¹) := by
      have compare := rpow_le_rpow (by norm_num : (0 : ℝ) ≤ (10 : ℝ)^3)
        ((by norm_num : (10 : ℝ)^3 ≤ 2000).trans lower) (by norm_num : 0 ≤ (3 : ℝ)⁻¹)
      rw [← rpow_natCast, ← rpow_mul (by norm_num : (0 : ℝ) ≤ 10)] at compare
      norm_num at compare
      exact (by norm_num : (8 : ℝ) < 10).trans_le (by simpa only [one_div] using compare)
    have cubeSmall : x ^ ((3 : ℝ)⁻¹) ≤ 0.3 * sqrt x := by
      have compare := mul_le_mul_of_nonneg_right sixthLower cubePositive.le
      rw [← rpow_add positive, show (6 : ℝ)⁻¹ + (3 : ℝ)⁻¹ = 1 / 2 by norm_num, ← sqrt_eq_rpow] at compare
      linarith only [compare]
    have fifth : Chebyshev.psi (x ^ ((5 : ℝ)⁻¹)) ≤ Chebyshev.psi (x ^ ((3 : ℝ)⁻¹)) :=
      Chebyshev.psi_mono (rpow_le_rpow_of_exponent_le one (by norm_num))
    have powers := Chebyshev.psi_sub_theta_le_psi_add_psi_add_psi x
    rw [show ((2 : ℝ)⁻¹) = 1 / 2 by norm_num, ← sqrt_eq_rpow] at powers
    have psiLower := (abs_le.mp (PsiFinite.psi_abs_sub_le_four_fifths_sqrt_to_one_billion
      (by linarith only [lower] : (1500 : ℝ) ≤ x) finite)).1
    have half := centralAbel_psi_le_twice ((by norm_num : (8 : ℝ) < 40).trans_le sqrtLower)
    have third := centralAbel_psi_le_twice cubeLarge
    have rootUpper : 40 * sqrt x ≤ x := by
      have compare := mul_le_mul_of_nonneg_right sqrtLower (sqrt_nonneg x)
      nlinarith only [compare, square]
    linarith only [psiLower, powers, fifth, half, third, cubeSmall, rootUpper]
  · have theta := (abs_le.mp (centralAbel_theta_schoenfeld analytic.le)).1
    have rootLarge : (1000 : ℝ) ≤ sqrt x := (le_sqrt (by norm_num) positive.le).mpr
      ((by norm_num : (1000 : ℝ)^2 ≤ 10^9).trans analytic.le)
    have logNonnegative : 0 ≤ log x := log_nonneg one
    have logProduct := mul_nonneg (sub_nonneg.mpr upperLog) (show 0 ≤ 27 + log x by linarith)
    have logSquare : log x ^ 2 ≤ 729 := by nlinarith only [logProduct]
    have factor : log x ^ 2 / (8 * π) ≤ sqrt x / 10 := by
      apply (div_le_iff₀ (by positivity : 0 < 8 * π)).mpr
      have piBound := mul_le_mul_of_nonneg_left (show (3 : ℝ) ≤ π from pi_gt_three.le)
        (show 0 ≤ sqrt x / 10 * 8 by positivity)
      nlinarith only [piBound, logSquare, rootLarge]
    have error := mul_le_mul_of_nonneg_left factor (sqrt_nonneg x)
    rw [show sqrt x * (log x ^ 2 / (8 * π)) = sqrt x * log x ^ 2 / (8 * π) by ring] at error
    nlinarith only [theta, error, square]

#print axioms centralOrdinary_theta_large_lower

end
end UnifiedSievePilot

