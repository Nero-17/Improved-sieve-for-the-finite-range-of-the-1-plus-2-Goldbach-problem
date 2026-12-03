import OrdinaryDirectedExp
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace UnifiedSievePilot

open Real Finset

private theorem centralSwitched_affineRatio_le {offset : ℝ} (nonnegative : 0 ≤ offset) :
    (1 + 0.010 * offset) * ((1 + offset / 90) / (1 + 0.0119 * offset)) ^ 2 ≤
      1 + 0.00872 * offset := by
  rw [div_pow, ← mul_div_assoc]
  apply (div_le_iff₀ (sq_pos_of_pos (by positivity : 0 < 1 + 0.0119 * offset))).mpr
  have cubeNonnegative := pow_nonneg nonnegative 3
  nlinarith only [nonnegative, sq_nonneg offset, cubeNonnegative]

private theorem centralSwitched_expAffine_le {offset : ℝ} :
    (1 + 0.00872 * offset) / exp (0.0075 * offset) ≤ 1.0109 := by
  have anchor := (ordinaryRationalExp_sound
    (argument := (1 - 0.0075 / 0.00872 : ℚ)) (scale := 1) (terms := 10)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
  norm_num [ordinaryRationalExp, Finset.sum_range_succ, Nat.factorial] at anchor
  have tangent : (0.00872 / 0.0075 : ℝ) / exp (1 - 0.0075 / 0.00872) ≤ 1.0109 := by
    apply (div_le_iff₀ (exp_pos _)).mpr
    norm_num at anchor ⊢
    linarith only [anchor]
  have affine : (0.0075 / 0.00872 : ℝ) * (1 + 0.00872 * offset) ≤
      exp (0.0075 * offset - (1 - 0.0075 / 0.00872)) := by
    have raw := add_one_le_exp (0.0075 * offset - (1 - 0.0075 / 0.00872))
    norm_num at raw ⊢
    linarith only [raw]
  apply le_trans _ tangent
  apply (div_le_div_iff₀ (exp_pos _) (exp_pos _)).mpr
  calc
    _ = ((0.0075 / 0.00872) * (1 + 0.00872 * offset)) *
        ((0.00872 / 0.0075) * exp (1 - 0.0075 / 0.00872)) := by ring
    _ ≤ exp (0.0075 * offset - (1 - 0.0075 / 0.00872)) *
        ((0.00872 / 0.0075) * exp (1 - 0.0075 / 0.00872)) :=
      mul_le_mul_of_nonneg_right affine (by positivity)
    _ = _ := by
      rw [mul_left_comm, ← exp_add]
      congr 2
      ring

/-- Compress the physical high-conductor charge using its sharpened affine slope. -/
theorem centralSwitched_high_twoBands_le {offset : ℝ} (nonnegative : 0 ≤ offset) :
    0.006765 * (1 + 0.010 * offset) * ((1 + offset / 90) / (1 + 0.0119 * offset)) ^ 2 *
      sqrt ((1 + 1.43 / exp (0.069 * offset)) / 2.43) / exp (0.0216 * offset) ≤
        0.004441 / exp (0.0141 * offset) + 0.002683 / exp (0.0831 * offset) := by
  let mixArg := (1 + 1.43 / exp (0.069 * offset)) / 2.43
  have mixNonnegative : 0 ≤ mixArg := by unfold mixArg; positivity
  have mixBound : sqrt mixArg ≤ 3 / 8 + (2 / 3) * mixArg := by
    nlinarith only [sq_nonneg (sqrt mixArg - 3 / 4), sq_sqrt mixNonnegative]
  have twoTerms : 0.006765 * 1.0109 * sqrt mixArg ≤ 0.004441 + 0.002683 / exp (0.069 * offset) := by
    calc
      _ ≤ (0.006765 * 1.0109) * (3 / 8 + (2 / 3) * mixArg) :=
        mul_le_mul_of_nonneg_left mixBound (by norm_num)
      _ = (0.006765 * 1.0109 * (3 / 8 + (2 / 3) / 2.43)) +
          (0.006765 * 1.0109 * ((2 / 3) * 1.43 / 2.43)) / exp (0.069 * offset) := by
        unfold mixArg
        ring
      _ ≤ _ := add_le_add (by norm_num) (div_le_div_of_nonneg_right (by norm_num) (exp_pos _).le)
  have denominator : exp (0.0216 * offset) = exp (0.0075 * offset) * exp (0.0141 * offset) := by
    rw [← exp_add]
    congr 1
    ring
  have fastDenominator : exp (0.0831 * offset) = exp (0.069 * offset) * exp (0.0141 * offset) := by
    rw [← exp_add]
    congr 1
    ring
  calc
    _ ≤ (0.006765 * (1 + 0.00872 * offset) * sqrt mixArg) / exp (0.0216 * offset) := by
      apply div_le_div_of_nonneg_right _ (exp_pos _).le
      rw [mul_assoc 0.006765 (1 + 0.010 * offset)]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (centralSwitched_affineRatio_le nonnegative) (by norm_num)) (sqrt_nonneg _)
    _ = (0.006765 * ((1 + 0.00872 * offset) / exp (0.0075 * offset)) * sqrt mixArg) /
        exp (0.0141 * offset) := by
      rw [denominator]
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    _ ≤ (0.006765 * 1.0109 * sqrt mixArg) / exp (0.0141 * offset) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left centralSwitched_expAffine_le (by norm_num)) (sqrt_nonneg _)) (exp_pos _).le
    _ ≤ (0.004441 + 0.002683 / exp (0.069 * offset)) / exp (0.0141 * offset) :=
      div_le_div_of_nonneg_right twoTerms (exp_pos _).le
    _ = _ := by
      rw [fastDenominator]
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring

#print axioms centralSwitched_high_twoBands_le

end UnifiedSievePilot
