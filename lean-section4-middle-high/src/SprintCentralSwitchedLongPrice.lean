import OrdinaryDirectedExp
import ChenSections.MiddleRevisedPrincipalNormalizer
import Mathlib.Analysis.Real.Pi.Bounds

namespace ChenSections.MiddleRevised

open Finset Real UnifiedSievePilot

noncomputable section

/-- The signed theta bound's reciprocal fee at a long logarithmic cutoff. -/
def centralSwitchedSchoenfeldFee (cutoff : ℝ) : ℝ :=
  (3 * cutoff + 6) * exp (-cutoff / 2) / (8 * π)

def centralSwitchedLongRawFee (length : ℝ) : ℝ :=
  ((3 / 2) * (4 / 27) * 1.4 * 1.3) * (length * centralSwitchedSchoenfeldFee ((31 / 96) * length))

private theorem centralSwitched_long_product_growth {length : ℝ} (lower : 90 ≤ length) :
    length * (3 * ((31 / 96) * length) + 6) ≤
      (90 * (3 * ((31 / 96) * 90) + 6)) * exp (0.0217 * (length - 90)) := by
  have offsetNonnegative := sub_nonneg.mpr lower
  have first : length ≤ 90 * exp (0.0112 * (length - 90)) := by
    have scaled := mul_le_mul_of_nonneg_left (add_one_le_exp (0.0112 * (length - 90)))
      (by norm_num : (0 : ℝ) ≤ 90)
    linarith only [scaled, lower]
  have second : 3 * ((31 / 96) * length) + 6 ≤
      (3 * ((31 / 96) * 90) + 6) * exp (0.0105 * (length - 90)) := by
    have scaled := mul_le_mul_of_nonneg_left (add_one_le_exp (0.0105 * (length - 90)))
      (by norm_num : (0 : ℝ) ≤ 3 * ((31 / 96) * 90) + 6)
    linarith only [scaled, lower]
  refine (mul_le_mul first second (by linarith only [lower]) (by positivity)).trans_eq ?_
  rw [show 0.0217 * (length - 90) = 0.0112 * (length - 90) + 0.0105 * (length - 90) by ring, exp_add]
  ring

private theorem centralSwitched_long_fee_anchor :
    0.759518 * centralSwitchedLongRawFee 90 ≤ 0.00005011 := by
  have expLower := (ordinaryRationalExp_sound (argument := (14.53125 : ℚ)) (scale := 16) (terms := 11)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
  norm_num [ordinaryRationalExp, Finset.sum_range_succ, Nat.factorial] at expLower
  have anchor : (2045690 : ℝ) ≤ exp 14.53125 := by linarith only [expLower]
  have inverse : exp (-(14.53125 : ℝ)) ≤ 1 / 2045690 := by
    rw [exp_neg, one_div]
    exact inv_anti₀ (by norm_num) anchor
  have piLower : (3.14159 : ℝ) ≤ π := by linarith only [pi_gt_d6]
  have thetaFee : centralSwitchedSchoenfeldFee ((31 / 96) * 90) ≤
      (3 * ((31 / 96) * 90) + 6) * (1 / 2045690) / (8 * 3.14159) := by
    unfold centralSwitchedSchoenfeldFee
    rw [show -((31 / 96 : ℝ) * 90) / 2 = -14.53125 by norm_num]
    exact div_le_div₀ (by norm_num)
      (mul_le_mul_of_nonneg_left inverse (by norm_num)) (by norm_num)
      (mul_le_mul_of_nonneg_left piLower (by norm_num))
  unfold centralSwitchedLongRawFee
  have scaled := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left thetaFee (by norm_num : (0 : ℝ) ≤ 90))
    (by norm_num : (0 : ℝ) ≤ (3 / 2) * (4 / 27) * 1.4 * 1.3)) (by norm_num : (0 : ℝ) ≤ 0.759518)
  exact scaled.trans (by norm_num)

/-- The additional physical long-column comparison is paid by the fast R012 band. -/
theorem centralSwitched_longPrice_le {length : ℝ} (lower : 90 ≤ length) :
    upperSwitchPrincipalNormalizer length * centralSwitchedLongRawFee length ≤
      0.00005011 * exp (-0.139 * (length - 90)) := by
  have feeNonnegative : 0 ≤ centralSwitchedLongRawFee length := by
    have lengthNonnegative : 0 ≤ length := by linarith only [lower]
    unfold centralSwitchedLongRawFee centralSwitchedSchoenfeldFee
    positivity
  have atAnchor : centralSwitchedLongRawFee length ≤
      centralSwitchedLongRawFee 90 * exp (-0.139 * (length - 90)) := by
    unfold centralSwitchedLongRawFee centralSwitchedSchoenfeldFee
    have growth := centralSwitched_long_product_growth lower
    have rate := exp_le_exp.mpr
      (show 0.0217 * (length - 90) - ((31 / 96) * length) / 2 ≤
        -((31 / 96) * 90) / 2 + -0.139 * (length - 90) by linarith only [lower])
    have combine :=
      (mul_le_mul_of_nonneg_right growth (exp_pos (-((31 / 96) * length) / 2)).le)
    have exactExponent : exp (0.0217 * (length - 90)) * exp (-((31 / 96) * length) / 2) =
        exp (0.0217 * (length - 90) - ((31 / 96) * length) / 2) := by
      rw [← exp_add]
      congr 1
      ring
    rw [mul_assoc (90 * (3 * ((31 / 96) * 90) + 6)), exactExponent] at combine
    have leading := combine.trans (mul_le_mul_of_nonneg_left rate (by norm_num))
    rw [exp_add, ← mul_assoc] at leading
    have scaled := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right leading (show 0 ≤ 8 * π by positivity))
      (by norm_num : (0 : ℝ) ≤ (3 / 2) * (4 / 27) * 1.4 * 1.3)
    refine le_trans (le_of_eq ?_) (scaled.trans_eq ?_) <;>
      simp only [div_eq_mul_inv] <;> ring
  calc
    _ ≤ 0.759518 * centralSwitchedLongRawFee length :=
      mul_le_mul_of_nonneg_right (upperSwitchPrincipalNormalizer_bounds lower).2 feeNonnegative
    _ ≤ 0.759518 * (centralSwitchedLongRawFee 90 * exp (-0.139 * (length - 90))) :=
      mul_le_mul_of_nonneg_left atAnchor (by norm_num)
    _ = (0.759518 * centralSwitchedLongRawFee 90) * exp (-0.139 * (length - 90)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right centralSwitched_long_fee_anchor (exp_pos _).le

#print axioms centralSwitched_longPrice_le

end

end ChenSections.MiddleRevised
