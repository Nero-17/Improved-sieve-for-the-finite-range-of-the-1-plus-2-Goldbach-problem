import SprintTailSwitchedHighTheta
import SprintTailPrimeCountBounds
import ChenSections.MiddleRevisedReciprocalMonotone

namespace UnifiedSievePilot

open Real ChenSections ChenSections.MiddleRevised

noncomputable section

private theorem sprintTailSwitched_exp_thirteen_ge : (200000 : ℝ) ≤ exp 13 := by
  calc
    _ ≤ (2.7 : ℝ) ^ (13 : ℕ) := by norm_num
    _ ≤ exp 1 ^ (13 : ℕ) := pow_le_pow_left₀ (by norm_num) (by linarith only [exp_one_gt_d9]) _
    _ = _ := by rw [← exp_nat_mul]; norm_num

/-- Uniform additive reciprocal-prime error in the logarithmic coordinate. -/
theorem sprintTailSwitched_reciprocal_logWindow [GeneralizedRiemannHypothesis] {left right : ℝ}
    (lower : 26 ≤ left) (ordered : left ≤ right) :
    reciprocalPrimeMass (exp left) (exp right) ≤ log right - log left + 0.0001 := by
  have expLarge : (10 ^ 11 : ℝ) ≤ exp left :=
    (log_le_iff_le_exp (by norm_num : (0 : ℝ) < 10 ^ 11)).mp
      (sprintTailPrimeCount_logOneHundredBillion_le.trans lower)
  have mass := sprintTailSwitched_reciprocal_le_high expLarge (exp_le_exp.mpr ordered)
  have sqrtExp : sqrt (exp left) = exp (left / 2) := by
    rw [sqrt_eq_rpow, rpow_def_of_pos (exp_pos _), log_exp]
    congr 1
    ring
  simp only [log_exp, sqrtExp] at mass
  have atAnchor : (3 * (26 : ℝ) + 6) * exp (-26 / 2) / (8 * π) ≤ 0.00005 := by
    rw [show (-26 / 2 : ℝ) = -13 by norm_num, exp_neg]
    have invExp : (exp 13)⁻¹ ≤ (200000 : ℝ)⁻¹ :=
      inv_anti₀ (by norm_num) sprintTailSwitched_exp_thirteen_ge
    have numerator := mul_le_mul_of_nonneg_left invExp (by norm_num : (0 : ℝ) ≤ 3 * 26 + 6)
    have denominator : (24 : ℝ) ≤ 8 * π := by linarith only [pi_gt_three]
    exact (div_le_div_of_nonneg_right numerator (by positivity)).trans
      ((div_le_div_of_nonneg_left (by norm_num) (by norm_num) denominator).trans (by norm_num))
  have small := (schoenfeld_reciprocal_charge_antitone (by norm_num : (0 : ℝ) ≤ 26) lower).trans atAnchor
  have fee : (4 * left + 6) / (8 * π * exp (left / 2)) ≤ 0.0001 := by
    calc
      _ = (4 * left + 6) * exp (-left / 2) / (8 * π) := by
        rw [show -left / 2 = -(left / 2) by ring, exp_neg]
        simp only [div_eq_mul_inv, mul_inv_rev]
        ring
      _ ≤ 2 * ((3 * left + 6) * exp (-left / 2) / (8 * π)) := by
        rw [← mul_div_assoc, ← mul_assoc]
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by linarith only [lower]) (exp_pos _).le) (by positivity)
      _ ≤ _ := by linarith only [small]
  linarith only [mass, fee]

/-- The exact historical short-diagonal cap at the actual tail lengths. -/
theorem sprintTailSwitched_shortReciprocal_le [GeneralizedRiemannHypothesis] {length : ℝ}
    (lower : 280 ≤ length) :
    reciprocalPrimeMass (exp ((3 / 32) * length - 1 / 80)) (exp ((17 / 48) * length)) ≤ 1.33217 := by
  let left := (3 / 32 : ℝ) * length - 1 / 80
  let right := (17 / 48 : ℝ) * length
  have leftLarge : 26 ≤ left := by dsimp [left]; linarith only [lower]
  have endpoints : left ≤ right := by dsimp [left, right]; linarith only [lower]
  have leftPositive : 0 < left := (by norm_num : (0 : ℝ) < 26).trans_le leftLarge
  have expLower := (ordinaryRationalExp_sound (argument := (1.33 : ℚ)) (scale := 2) (terms := 8)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
  norm_num [ordinaryRationalExp, Finset.sum_range_succ, Nat.factorial] at expLower
  have logCap : log (3.78 : ℝ) ≤ 1.33 := (log_le_iff_le_exp (by norm_num)).mpr (by linarith only [expLower])
  have ratio : right / left ≤ 3.78 := (div_le_iff₀ leftPositive).mpr (by
    dsimp [left, right]
    linarith only [lower])
  have logRatio := (log_le_log (div_pos (leftPositive.trans_le endpoints) leftPositive) ratio).trans logCap
  rw [log_div (leftPositive.trans_le endpoints).ne' leftPositive.ne'] at logRatio
  exact (sprintTailSwitched_reciprocal_logWindow leftLarge endpoints).trans (by linarith only [logRatio])

#print axioms sprintTailSwitched_reciprocal_logWindow
#print axioms sprintTailSwitched_shortReciprocal_le

end

end UnifiedSievePilot
