import SprintCentralSievePrimeCount
import SprintCentralAbelTheta

namespace UnifiedSievePilot

open Real ChenSections

noncomputable section

open private centralCount_theta_coarse from SprintCentralSievePrimeCount

private theorem centralTerminal_psi_le_four {x : ℝ} (lower : 1 ≤ x) :
    Chebyshev.psi x ≤ 4 * x := by
  have positive : 0 < x := zero_lt_one.trans_le lower
  have squareRootPositive : 0 < sqrt x := sqrt_pos.mpr positive
  have logarithm := log_le_sub_one_of_pos (div_pos squareRootPositive (by norm_num : (0 : ℝ) < 2))
  rw [log_div squareRootPositive.ne' (by norm_num), log_sqrt positive.le] at logarithm
  have logBound : log x ≤ sqrt x := by linarith only [logarithm, log_two_lt_d9]
  have logFour : log 4 ≤ (2 : ℝ) := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, log_pow]
    norm_num
    linarith only [log_two_lt_d9]
  have rootSquare := sq_sqrt positive.le
  have logarithmic := mul_le_mul_of_nonneg_left logBound (show 0 ≤ 2 * sqrt x by positivity)
  have linear := mul_le_mul_of_nonneg_right logFour positive.le
  nlinarith only [Chebyshev.psi_le lower, rootSquare, logarithmic, linear]

private theorem centralTerminal_psiThetaGap {x : ℝ} (lower : 4500 ≤ x) :
    Chebyshev.psi x - Chebyshev.theta x ≤ 8 * sqrt x := by
  have xLarge : 1 ≤ x := by linarith only [lower]
  have positive : 0 < x := zero_lt_one.trans_le xLarge
  let root := x ^ (1 / 6 : ℝ)
  have rootNonnegative : 0 ≤ root := rpow_nonneg positive.le _
  have representation : root ^ 6 = x := by
    unfold root
    rw [← rpow_natCast, ← rpow_mul positive.le]
    norm_num
  have rootLower : 2 ≤ root := by
    by_contra! tooSmall
    have power := pow_lt_pow_left₀ tooSmall rootNonnegative (show (6 : ℕ) ≠ 0 by decide)
    rw [representation] at power
    norm_num at power
    linarith only [lower, power]
  have squareRoot : sqrt x = root ^ 3 := by
    rw [← representation, show root ^ 6 = (root ^ 3)^2 by ring, sqrt_sq (pow_nonneg rootNonnegative _)]
  have squarePower : x ^ (2 : ℝ)⁻¹ = sqrt x := by rw [sqrt_eq_rpow, one_div]
  have cubePower : x ^ (3 : ℝ)⁻¹ = root ^ 2 := by
    unfold root
    rw [← rpow_natCast, ← rpow_mul positive.le]
    norm_num
  have squareLarge : 1 ≤ sqrt x := by rw [← sqrt_one]; exact sqrt_le_sqrt xLarge
  have cubeLarge : 1 ≤ root ^ 2 := (by norm_num : (1 : ℝ) ≤ 2 ^ 2).trans
    (pow_le_pow_left₀ (by norm_num) rootLower 2)
  have fifthBelowCube : x ^ (5 : ℝ)⁻¹ ≤ x ^ (3 : ℝ)⁻¹ :=
    rpow_le_rpow_of_exponent_le xLarge (by norm_num)
  have cubeBelow : 2 * root ^ 2 ≤ sqrt x := by
    rw [squareRoot, show root ^ 3 = root * root ^ 2 by ring]
    exact mul_le_mul_of_nonneg_right rootLower (sq_nonneg root)
  have expansion := Chebyshev.psi_sub_theta_le_psi_add_psi_add_psi x
  have minor := Chebyshev.psi_mono fifthBelowCube
  rw [squarePower, cubePower] at expansion
  rw [cubePower] at minor
  linarith only [expansion, minor, centralTerminal_psi_le_four squareLarge,
    centralTerminal_psi_le_four cubeLarge, cubeBelow]

private theorem centralTerminal_theta_lower_high [GeneralizedRiemannHypothesis] {x : ℝ}
    (lower : 10 ^ 9 ≤ x) : 0.8 * x ≤ Chebyshev.theta x := by
  have positive : 0 < x := (by norm_num : (0 : ℝ) < 10 ^ 9).trans_le lower
  have logLarge : 12 ≤ log x := by
    have power := log_le_log (by positivity : (0 : ℝ) < 2^20)
      ((by norm_num : (2 : ℝ)^20 ≤ 10^9).trans lower)
    rw [log_pow] at power
    norm_num at power
    linarith only [power, log_two_gt_d9]
  have logNonnegative : 0 ≤ log x := by linarith only [logLarge]
  have sqrtExp : sqrt x = exp (log x / 2) := by
    rw [← log_sqrt positive.le, exp_log (sqrt_pos.mpr positive)]
  have taylor := sum_le_exp_of_nonneg (div_nonneg logNonnegative (by norm_num : (0 : ℝ) ≤ 2)) 4
  norm_num [Finset.sum_range_succ, Nat.factorial] at taylor
  have third : log x ^ 3 / 48 ≤ sqrt x := by
    rw [sqrtExp]
    nlinarith only [taylor, logNonnegative, sq_nonneg (log x)]
  have logarithmBound : log x ^ 2 ≤ 4 * sqrt x := by
    nlinarith only [third, mul_le_mul_of_nonneg_right logLarge (sq_nonneg (log x))]
  have loss : sqrt x * log x ^ 2 / (8 * π) ≤ x / 5 := by
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < 8 * π)).mpr
    have numerator := mul_le_mul_of_nonneg_left logarithmBound (sqrt_nonneg x)
    have denominator := mul_le_mul_of_nonneg_left (show (3 : ℝ) ≤ π by linarith only [pi_gt_d4])
      (show 0 ≤ x / 5 * 8 by positivity)
    nlinarith only [numerator, denominator, sq_sqrt positive.le, positive]
  linarith only [(abs_le.mp (centralAbel_theta_schoenfeld lower)).1, loss]

/-- Uniform signed Chebyshev bounds at the physical central square cutoff. -/
theorem sprintCentralTerminal_theta_bounds [GeneralizedRiemannHypothesis] {x : ℝ} (lower : 4500 ≤ x) :
    0.8 * x ≤ Chebyshev.theta x ∧ Chebyshev.theta x ≤ 1.02 * x := by
  refine ⟨?_, centralCount_theta_coarse (by linarith only [lower])⟩
  by_cases finite : x ≤ 10 ^ 9
  · have nonnegative : 0 ≤ x := by linarith only [lower]
    have sqrtLower : 44 ≤ sqrt x := (le_sqrt (by norm_num) nonnegative).mpr (by linarith only [lower])
    have bound := mul_le_mul_of_nonneg_right sqrtLower (sqrt_nonneg x)
    have psi := (abs_le.mp (PsiFinite.psi_abs_sub_le_four_fifths_sqrt_to_one_billion
      (by linarith only [lower]) finite)).1
    nlinarith only [bound, sq_sqrt nonnegative, psi, centralTerminal_psiThetaGap lower]
  · exact centralTerminal_theta_lower_high (le_of_not_ge finite)

#print axioms sprintCentralTerminal_theta_bounds

end

end UnifiedSievePilot
