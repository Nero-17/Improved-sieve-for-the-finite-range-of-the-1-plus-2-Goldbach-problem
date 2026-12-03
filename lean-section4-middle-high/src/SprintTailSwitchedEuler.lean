import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic
import OrdinaryDirectedExp

namespace UnifiedSievePilot

open Real

noncomputable section

/-- Prime-product correction in the original-radius principal price. -/
def sprintSwitchedEulerCorrection (length : ℝ) : ℝ :=
  exp (1 / ((3 / 32) * (exp ((3 / 32) * length) - 2))) /
    (1 - 1 / (exp ((3 / 32) * length - 1 / 80) - 2)) ^ 2

private theorem sprintSwitched_anchor_z : (4616.99 : ℝ) ≤ exp (135 / 16) := by
  have enclosure := ordinaryRationalExp_sound (argument := (135 / 16 : ℚ))
    (scale := 16) (terms := 12) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have lower := enclosure.1
  norm_num [ordinaryRationalExp, Finset.sum_range_succ, Nat.factorial] at lower ⊢
  linarith only [lower]

private theorem sprintSwitched_anchor_w : (4559.64 : ℝ) ≤ exp (135 / 16 - 1 / 80) := by
  have enclosure := ordinaryRationalExp_sound (argument := (135 / 16 - 1 / 80 : ℚ))
    (scale := 16) (terms := 12) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have lower := enclosure.1
  norm_num [ordinaryRationalExp, Finset.sum_range_succ, Nat.factorial] at lower ⊢
  linarith only [lower]

private theorem sprintSwitched_anchor_correction :
    exp (1 / ((3 / 32) * (4616.99 - 2))) ≤ (1.00231399 : ℝ) := by
  have enclosure := ordinaryRationalExp_sound (argument := (1 / ((3 / 32) * (4616.99 - 2)) : ℚ))
    (scale := 1) (terms := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have upper := enclosure.2
  norm_num [ordinaryRationalExp, Finset.sum_range_succ, Nat.factorial] at upper ⊢
  linarith only [upper]

private theorem sprintSwitched_reciprocalAnchor {current anchor ratio : ℝ}
    (anchorLower : 2 < anchor) (ratioUpper : ratio ≤ 1) (ratioPos : 0 < ratio)
    (identity : ratio * current = anchor) : 1 / (current - 2) ≤ ratio / (anchor - 2) := by
  have currentLower : 2 < current := by
    by_contra! small
    have bound := mul_le_mul_of_nonneg_left small ratioPos.le
    linarith only [anchorLower, ratioUpper, identity, bound]
  apply (div_le_div_iff₀ (sub_pos.mpr currentLower) (sub_pos.mpr anchorLower)).2
  nlinarith only [identity, ratioUpper]

/-- Bound the exact Euler correction by its anchor value times a decaying
factor. Convexity of the exponential and the reciprocal estimate give a
linear chord in `exp (-(3/32) * (length - 90))`. -/
theorem sprintSwitchedEulerCorrection_le {length : ℝ} (lengthLower : 90 ≤ length) :
    sprintSwitchedEulerCorrection length - 1 ≤
      0.002754 / exp ((3 / 32) * (length - 90)) := by
  let ratio := 1 / exp ((3 / 32) * (length - 90))
  have ratioPos : 0 < ratio := by unfold ratio; positivity
  have mainExpGeOne : 1 ≤ exp ((3 / 32) * (length - 90)) := by
    simpa only [exp_zero] using exp_le_exp.mpr
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 32) (sub_nonneg.mpr lengthLower))
  have ratioUpper : ratio ≤ 1 := (div_le_one (exp_pos _)).2 mainExpGeOne
  have transport (shift : ℝ) : ratio * exp ((3 / 32) * length - shift) = exp (135 / 16 - shift) := by
    unfold ratio
    rw [one_div_mul_eq_div, ← exp_sub]
    congr 1 <;> ring
  have z := sprintSwitched_reciprocalAnchor (by linarith only [sprintSwitched_anchor_z])
    ratioUpper ratioPos (by simpa only [sub_zero] using transport 0)
  have w := sprintSwitched_reciprocalAnchor (by linarith only [sprintSwitched_anchor_w])
    ratioUpper ratioPos (transport (1 / 80))
  have zBound : 1 / ((3 / 32) * (exp ((3 / 32) * length) - 2)) ≤
      ratio * (1 / ((3 / 32) * (4616.99 - 2))) := by
    have step := z.trans (div_le_div_of_nonneg_left ratioPos.le (by norm_num : (0 : ℝ) < 4616.99 - 2)
      (sub_le_sub_right sprintSwitched_anchor_z 2))
    have normalized := mul_le_mul_of_nonneg_left step (by norm_num : (0 : ℝ) ≤ 1 / (3 / 32))
    convert normalized using 1 <;> simp only [div_eq_mul_inv, mul_inv_rev, one_mul] <;> ring
  have exponential : exp (1 / ((3 / 32) * (exp ((3 / 32) * length) - 2))) ≤
      1 + ratio * (1.00231399 - 1) := by
    have chord := convexOn_exp.2 (Set.mem_univ (0 : ℝ))
      (Set.mem_univ (1 / ((3 / 32) * (4616.99 - 2)) : ℝ))
      (sub_nonneg.mpr ratioUpper) ratioPos.le (by ring : 1 - ratio + ratio = 1)
    simp only [smul_eq_mul, mul_zero, zero_add, exp_zero, mul_one] at chord
    have anchor := mul_le_mul_of_nonneg_left sprintSwitched_anchor_correction ratioPos.le
    have first := (exp_le_exp.mpr zBound).trans chord
    linarith only [first, anchor]
  let collision : ℝ := 1 / (exp ((3 / 32) * length - 1 / 80) - 2)
  let atAnchor : ℝ := 1 / (4559.64 - 2)
  have collisionBound : collision ≤ ratio * atAnchor := by
    have transportBound := w.trans (div_le_div_of_nonneg_left ratioPos.le (by norm_num : (0 : ℝ) < 4559.64 - 2)
      (sub_le_sub_right sprintSwitched_anchor_w 2))
    simpa only [collision, atAnchor, div_eq_mul_inv, one_mul] using transportBound
  have atAnchorNonneg : 0 ≤ atAnchor := by norm_num [atAnchor]
  have againstAnchor : ratio * atAnchor ≤ atAnchor := by
    nlinarith only [mul_le_mul_of_nonneg_right ratioUpper atAnchorNonneg]
  have staticDenPos : 0 < 1 - atAnchor := by norm_num [atAnchor]
  have mixedDenPos : 0 < 1 - ratio * atAnchor := by linarith only [againstAnchor, staticDenPos]
  have actualDenPos : 0 < 1 - collision := by linarith only [collisionBound, mixedDenPos]
  have reciprocal : 1 / (1 - collision) ≤ 1 + ratio * (1 / (1 - atAnchor) - 1) := by
    calc
      _ ≤ 1 / (1 - ratio * atAnchor) :=
        div_le_div_of_nonneg_left zero_le_one mixedDenPos (by linarith only [collisionBound])
      _ = 1 + (ratio * atAnchor) / (1 - ratio * atAnchor) := by
        field_simp [mixedDenPos.ne'] <;> ring
      _ ≤ 1 + (ratio * atAnchor) / (1 - atAnchor) :=
        add_le_add (le_refl _) (div_le_div_of_nonneg_left (mul_nonneg ratioPos.le atAnchorNonneg)
          staticDenPos (by linarith only [againstAnchor]))
      _ = _ := by field_simp [staticDenPos.ne'] <;> ring
  have ratioSquared : ratio ^ 2 ≤ ratio := by
    nlinarith only [mul_le_mul_of_nonneg_left ratioUpper ratioPos.le]
  have collisionSquared : (1 / (1 - collision)) ^ 2 ≤ 1 + ratio * (1.00043898 - 1) := by
    have square := pow_le_pow_left₀ (by positivity : 0 ≤ 1 / (1 - collision)) reciprocal 2
    refine square.trans ?_
    have coefficient := mul_le_mul_of_nonneg_right ratioSquared
      (sq_nonneg (1 / (1 - atAnchor) - 1))
    norm_num [atAnchor] at coefficient ⊢
    nlinarith only [coefficient, ratioPos.le]
  have product := mul_le_mul exponential collisionSquared (by positivity)
    (show 0 ≤ 1 + ratio * (1.00231399 - 1) by positivity)
  have coefficient := mul_le_mul_of_nonneg_right ratioSquared
    (by norm_num : (0 : ℝ) ≤ (1.00231399 - 1) * (1.00043898 - 1))
  unfold sprintSwitchedEulerCorrection
  change exp (1 / ((3 / 32) * (exp ((3 / 32) * length) - 2))) / (1 - collision) ^ 2 - 1 ≤ _
  have rewrite : (0.002754 : ℝ) / exp ((3 / 32) * (length - 90)) = 0.002754 * ratio := by
    unfold ratio
    ring
  rw [rewrite, div_eq_mul_inv, ← inv_pow]
  simp only [one_div] at product ⊢
  nlinarith only [product, coefficient, ratioPos.le]

#print axioms sprintSwitchedEulerCorrection_le

end

end UnifiedSievePilot
