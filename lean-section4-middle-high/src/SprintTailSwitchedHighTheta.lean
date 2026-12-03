import PilotZetaHighTheta
import ChenSections.MiddleRevisedReciprocalTail

namespace UnifiedSievePilot

open Real Set ChenSections ChenSections.MiddleRevised

noncomputable section

private theorem sprintTailSwitched_psi_le_six {x : ℝ} (above : 1 ≤ x) : Chebyshev.psi x ≤ 6 * x := by
  have positive := zero_lt_one.trans_le above
  have rootPositive := sqrt_pos.mpr positive
  have logOrder : log x ≤ 2 * sqrt x := by
    have logRoot := Real.log_le_sub_one_of_pos rootPositive
    have fromRoot : log x = 2 * log (sqrt x) := by
      conv_lhs => rw [← sq_sqrt positive.le, Real.log_pow]
      norm_num
    linarith only [fromRoot, logRoot]
  have four : log (4 : ℝ) ≤ 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
    norm_num
    linarith only [Real.log_two_lt_d9]
  have rootPayment := mul_le_mul_of_nonneg_left logOrder (show 0 ≤ 2 * sqrt x by positivity)
  have rootSquare := sq_sqrt positive.le
  nlinarith only [Chebyshev.psi_le above, mul_le_mul_of_nonneg_right four positive.le, rootPayment, rootSquare]

private theorem sprintTailSwitched_primePowers_le {x : ℝ} (above : 1 ≤ x) :
    Chebyshev.psi x - Chebyshev.theta x ≤ 18 * sqrt x := by
  have rootAbove : 1 ≤ sqrt x := by simpa using sqrt_le_sqrt above
  have cubeAbove : 1 ≤ x ^ ((3 : ℝ)⁻¹) := one_le_rpow above (by norm_num)
  have fifthAbove : 1 ≤ x ^ ((5 : ℝ)⁻¹) := one_le_rpow above (by norm_num)
  have cubeBelow : x ^ ((3 : ℝ)⁻¹) ≤ sqrt x := by
    rw [sqrt_eq_rpow]
    exact rpow_le_rpow_of_exponent_le above (by norm_num)
  have fifthBelow : x ^ ((5 : ℝ)⁻¹) ≤ sqrt x := by
    rw [sqrt_eq_rpow]
    exact rpow_le_rpow_of_exponent_le above (by norm_num)
  have powers := Chebyshev.psi_sub_theta_le_psi_add_psi_add_psi x
  rw [show x ^ ((2 : ℝ)⁻¹) = sqrt x by rw [sqrt_eq_rpow, one_div]] at powers
  have first := sprintTailSwitched_psi_le_six rootAbove
  have second := (sprintTailSwitched_psi_le_six cubeAbove).trans
    (mul_le_mul_of_nonneg_left cubeBelow (by norm_num))
  have third := (sprintTailSwitched_psi_le_six fifthAbove).trans
    (mul_le_mul_of_nonneg_left fifthBelow (by norm_num))
  linarith only [powers, first, second, third]

/-- One-sided Schoenfeld precision and twice that precision for the lower
side suffice for the tail reciprocal cutoff and both weighted columns. -/
theorem sprintTailSwitched_highTheta [GeneralizedRiemannHypothesis] {x : ℝ}
    (lower : 10 ^ 11 ≤ x) :
    Chebyshev.theta x - x ≤ sqrt x * log x ^ 2 / (8 * π) ∧
      -(Chebyshev.theta x - x) ≤ 2 * (sqrt x * log x ^ 2 / (8 * π)) := by
  have xPositive : 0 < x := (by norm_num : (0 : ℝ) < 10 ^ 11).trans_le lower
  have logLower : 24 ≤ log x := by
    have before : (2 : ℝ) ^ (35 : ℕ) ≤ x := (by norm_num : (2 : ℝ) ^ (35 : ℕ) ≤ 10 ^ 11).trans lower
    have order := log_le_log (by positivity : 0 < (2 : ℝ) ^ (35 : ℕ)) before
    rw [Real.log_pow] at order
    norm_num at order
    linarith only [order, Real.log_two_gt_d9]
  have psi := abs_le.mp (PilotZetaSmoothing.pilot_explicit_psi_at_least_one_billion x
    ((by norm_num : (10 ^ 9 : ℝ) ≤ 10 ^ 11).trans lower))
  have psiFee : sqrt x * (log x ^ 2 / (8 * π) - 0.2985 * log x + 4.64) ≤
      sqrt x * log x ^ 2 / (8 * π) := by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith only [logLower]) (sqrt_nonneg x)
  have powers := sprintTailSwitched_primePowers_le ((by norm_num : (1 : ℝ) ≤ 10 ^ 11).trans lower)
  have powerFee : 18 * sqrt x ≤ sqrt x * log x ^ 2 / (8 * π) := by
    rw [mul_div_assoc, mul_comm 18]
    apply mul_le_mul_of_nonneg_left _ (sqrt_nonneg x)
    apply (le_div_iff₀ (by positivity)).2
    have logarithm := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 24) logLower 2
    linarith only [logarithm, Real.pi_lt_d4]
  exact ⟨by linarith only [Chebyshev.theta_le_psi x, psi.2, psiFee],
    by linarith only [psi.1, psiFee, powers, powerFee]⟩

private theorem sprintTailSwitched_reciprocalKernel_scale {x : ℝ} (oneLt : 1 < x) :
    reciprocalKernel x * (sqrt x * log x ^ 2 / (8 * π)) = log x / (8 * π * sqrt x) := by
  have positive := zero_lt_one.trans oneLt
  have rootPositive := sqrt_pos.mpr positive
  unfold reciprocalKernel
  field_simp [positive.ne', (log_pos oneLt).ne', Real.pi_ne_zero, rootPositive.ne']
  nlinarith only [sq_sqrt positive.le]

/-- Uniform reciprocal-prime upper bound for any interval above 10¹¹. -/
theorem sprintTailSwitched_reciprocal_le_high [GeneralizedRiemannHypothesis] {left right : ℝ}
    (lower : 10 ^ 11 ≤ left) (ordered : left ≤ right) :
    reciprocalPrimeMass left right ≤ log (log right) - log (log left) +
      (4 * log left + 6) / (8 * π * sqrt left) := by
  have oneLeft := (by norm_num : (1 : ℝ) < 10 ^ 11).trans_le lower
  have oneRight := oneLeft.trans_le ordered
  have leftNonneg : 0 ≤ reciprocalKernel left := by unfold reciprocalKernel; positivity [log_pos oneLeft]
  have rightNonneg : 0 ≤ reciprocalKernel right := by unfold reciprocalKernel; positivity [log_pos oneRight]
  have rightFee := mul_le_mul_of_nonneg_left (sprintTailSwitched_highTheta (lower.trans ordered)).1 rightNonneg
  rw [sprintTailSwitched_reciprocalKernel_scale oneRight] at rightFee
  have leftFee := mul_le_mul_of_nonneg_left (sprintTailSwitched_highTheta lower).2 leftNonneg
  rw [mul_neg, mul_left_comm _ 2, sprintTailSwitched_reciprocalKernel_scale oneLeft] at leftFee
  have integrated := reciprocalDefect_integral_le_schoenfeld oneLeft ordered
    (fun x member => (sprintTailSwitched_highTheta (lower.trans member.1)).1)
  have signed := reciprocalPrimeMass_signed_defect oneLeft ordered
  have terminalNonneg : 0 ≤ (log right + 6) / (8 * π * sqrt right) := by positivity [log_pos oneRight]
  have algebra : log right / (8 * π * sqrt right) + 2 * (log left / (8 * π * sqrt left)) +
      ((2 * log left + 6) / sqrt left - (2 * log right + 6) / sqrt right) / (8 * π) =
      (4 * log left + 6) / (8 * π * sqrt left) - (log right + 6) / (8 * π * sqrt right) := by
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  linarith only [signed, leftFee, rightFee, integrated, algebra, terminalNonneg]

#print axioms sprintTailSwitched_highTheta
#print axioms sprintTailSwitched_reciprocal_le_high

end

end UnifiedSievePilot
