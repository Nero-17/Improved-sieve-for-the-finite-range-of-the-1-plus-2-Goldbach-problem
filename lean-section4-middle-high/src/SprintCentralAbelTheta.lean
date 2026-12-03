import PilotZetaHighTheta
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

namespace UnifiedSievePilot

open Real ChenSections

private theorem centralAbel_psi_le_twice [GeneralizedRiemannHypothesis] {x : ℝ}
    (lower : 8 < x) : Chebyshev.psi x ≤ 2 * x := by
  have positive : 0 < x := by linarith only [lower]
  have rootPositive := sqrt_pos.mpr positive
  have rootSquare := sq_sqrt positive.le
  rcases le_or_gt x ((10 : ℝ)^9) with finite | large
  · have estimate := (abs_le.mp (PsiFinite.psi_abs_sub_le_sqrt_to_one_billion lower finite)).2
    have rootOne : 1 ≤ sqrt x := by
      simpa using sqrt_le_sqrt (show 1 ≤ x by linarith only [lower])
    have rootLe : sqrt x ≤ x := by
      have compared := mul_le_mul_of_nonneg_right rootOne rootPositive.le
      nlinarith only [compared, rootSquare]
    linarith only [estimate, rootLe]
  · have estimate := (abs_le.mp
      (PilotZetaSmoothing.pilot_explicit_psi_at_least_one_billion x large.le)).2
    have logLarge : 16 ≤ log x := by
      have powerBound : (2 : ℝ)^24 ≤ x := (by norm_num : (2 : ℝ)^24 ≤ 10^9).trans large.le
      have logBound := log_le_log (by positivity : 0 < (2 : ℝ)^24) powerBound
      rw [log_pow] at logBound
      norm_num at logBound
      linarith only [logBound, Real.log_two_gt_d9]
    have series := sum_le_exp_of_nonneg (show 0 ≤ log x / 2 by linarith only [logLarge]) 3
    norm_num [Finset.sum_range_succ, Nat.factorial] at series
    have rootIdentity : exp (log x / 2) = sqrt x := by
      rw [sqrt_eq_rpow, Real.rpow_def_of_pos positive, div_eq_mul_inv]
      congr 1
      ring
    rw [rootIdentity] at series
    have quotient : log x ^ 2 / (8 * π) ≤ sqrt x := by
      apply (div_le_iff₀ (by positivity : (0 : ℝ) < 8 * π)).2
      have atOne := mul_le_mul_of_nonneg_left (show 1 ≤ π by linarith only [pi_gt_three])
        (show 0 ≤ 8 * sqrt x by positivity)
      nlinarith only [series, logLarge, atOne]
    have bracket : log x ^ 2 / (8 * π) - 0.2985 * log x + 4.64 ≤ sqrt x := by
      linarith only [quotient, logLarge]
    have product := mul_le_mul_of_nonneg_left bracket rootPositive.le
    nlinarith only [estimate, product, rootSquare]

private theorem centralAbel_prime_power_le [GeneralizedRiemannHypothesis] {x : ℝ}
    (lower : 10^12 ≤ x) : Chebyshev.psi x - Chebyshev.theta x ≤ 2.4 * sqrt x := by
  have nonneg : 0 ≤ x := by linarith only [lower, show (0 : ℝ) ≤ 10^12 by norm_num]
  have aboveOne : 1 ≤ x := by linarith only [lower, show (1 : ℝ) ≤ 10^12 by norm_num]
  have sixthLower : (10 : ℝ) ≤ x ^ ((6 : ℝ)⁻¹) := by
    have compare := rpow_le_rpow (by positivity : (0 : ℝ) ≤ (10 : ℝ)^6)
      ((by norm_num : (10 : ℝ)^6 ≤ 10^12).trans lower) (by norm_num : 0 ≤ (6 : ℝ)⁻¹)
    rw [← rpow_natCast, ← rpow_mul (by norm_num : (0 : ℝ) ≤ 10)] at compare
    norm_num at compare
    simpa only [one_div] using compare
  have cubeLarge : 8 < x ^ ((3 : ℝ)⁻¹) := (by norm_num : (8 : ℝ) < 10).trans_le
    (sixthLower.trans (rpow_le_rpow_of_exponent_le aboveOne (by norm_num)))
  have rootLarge : 8 < sqrt x := by
    rw [sqrt_eq_rpow]
    exact cubeLarge.trans_le (rpow_le_rpow_of_exponent_le aboveOne (by norm_num))
  have cubeSmall : 10 * x ^ ((3 : ℝ)⁻¹) ≤ sqrt x := by
    rw [sqrt_eq_rpow, show (1 / 2 : ℝ) = (6 : ℝ)⁻¹ + (3 : ℝ)⁻¹ by norm_num,
      rpow_add (by linarith only [aboveOne] : 0 < x)]
    exact mul_le_mul_of_nonneg_right sixthLower (rpow_nonneg nonneg _)
  have fifthSmall : Chebyshev.psi (x ^ ((5 : ℝ)⁻¹)) ≤ Chebyshev.psi (x ^ ((3 : ℝ)⁻¹)) :=
    Chebyshev.psi_mono (rpow_le_rpow_of_exponent_le aboveOne (by norm_num))
  have powers := Chebyshev.psi_sub_theta_le_psi_add_psi_add_psi x
  rw [show x ^ ((2 : ℝ)⁻¹) = sqrt x by rw [sqrt_eq_rpow, one_div]] at powers
  linarith only [powers, fifthSmall, centralAbel_psi_le_twice cubeLarge,
    centralAbel_psi_le_twice rootLarge, cubeSmall]

/-- Actual symmetric Schoenfeld coefficient on the entire high range,
using the finite certificates and the analytic ψ estimate. -/
theorem centralAbel_theta_schoenfeld [GeneralizedRiemannHypothesis] {x : ℝ}
    (lower : 10^9 ≤ x) : |Chebyshev.theta x - x| ≤ sqrt x * log x ^ 2 / (8 * π) := by
  rcases le_or_gt x ((10 : ℝ)^12) with finite | large
  · exact PilotZetaSmoothing.pilot_theta_high_to_one_trillion x lower finite
  have logLarge : 26 ≤ log x := by
    have powerBound : (2 : ℝ)^39 ≤ x := (by norm_num : (2 : ℝ)^39 ≤ 10^12).trans large.le
    have logBound := log_le_log (by positivity : 0 < (2 : ℝ)^39) powerBound
    rw [log_pow] at logBound
    norm_num at logBound
    linarith only [logBound, Real.log_two_gt_d9]
  have estimate := abs_le.mp (PilotZetaSmoothing.pilot_explicit_psi_at_least_one_billion x lower)
  have powerPayment := centralAbel_prime_power_le large.le
  have reduction : sqrt x * (log x ^ 2 / (8 * π) - 0.2985 * log x + 4.64) +
      2.4 * sqrt x ≤ sqrt x * log x ^ 2 / (8 * π) := by
    rw [mul_div_assoc]
    nlinarith only [mul_nonneg (sqrt_nonneg x) (show 0 ≤ 0.2985 * log x - 4.64 - 2.4 by
      linarith only [logLarge])]
  have nonnegative : 0 ≤ 2.4 * sqrt x := by positivity
  exact abs_le.mpr ⟨by linarith only [estimate.1, powerPayment, reduction],
    by linarith only [estimate.2, Chebyshev.theta_le_psi x, reduction, nonnegative]⟩

#print axioms centralAbel_theta_schoenfeld

end UnifiedSievePilot
