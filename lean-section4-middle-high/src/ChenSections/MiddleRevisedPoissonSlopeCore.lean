import Mathlib

/-! The three-branch envelope's scalar Poisson comparison. -/
namespace ChenSections.MiddleRevised
open Real

noncomputable section

private theorem three_decay_poisson_bound {area linear quadratic : ℝ}
    (areaPositive : 0 < area) (linearPositive : 0 < linear) (quadraticPositive : 0 < quadratic)
    (width height : ℝ) :
    (width ^ 2 + height ^ 2) *
      (if height = 0 then area else min area (min (linear / |height|) (quadratic / height ^ 2))) ≤
      max (area * width ^ 2 + linear ^ 2 / area) (quadratic + linear ^ 2 * width ^ 2 / quadratic) := by
  by_cases zero : height = 0
  · rw [ite_eq_left zero, zero, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero, mul_comm]
    exact (le_add_of_nonneg_right (div_nonneg (sq_nonneg _) areaPositive.le)).trans (le_max_left _ _)
  rw [ite_eq_right zero, ← sq_abs height]
  let radius := |height|
  let lower := linear / area
  let upper := quadratic / linear
  have radiusPositive : 0 < radius := abs_pos.mpr zero
  have lowerPositive : 0 < lower := div_pos linearPositive areaPositive
  have upperPositive : 0 < upper := div_pos quadraticPositive linearPositive
  change (width ^ 2 + radius ^ 2) * min area (min (linear / radius) (quadratic / radius ^ 2)) ≤ _
  by_cases low : radius ≤ lower
  · calc
      _ ≤ (width ^ 2 + radius ^ 2) * area :=
        mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
      _ ≤ (width ^ 2 + lower ^ 2) * area :=
        mul_le_mul_of_nonneg_right (add_le_add_right (pow_le_pow_left₀ radiusPositive.le low 2) _) areaPositive.le
      _ = area * width ^ 2 + linear ^ 2 / area := by
        dsimp only [lower]
        field_simp [areaPositive.ne']
      _ ≤ _ := le_max_left _ _
  by_cases high : upper ≤ radius
  · have reciprocal := div_le_div_of_nonneg_left (sq_nonneg width) (pow_pos upperPositive 2)
      (pow_le_pow_left₀ upperPositive.le high 2)
    calc
      _ ≤ (width ^ 2 + radius ^ 2) * (quadratic / radius ^ 2) :=
        mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_right _ _)) (by positivity)
      _ = quadratic * (1 + width ^ 2 / radius ^ 2) := by
        field_simp [radiusPositive.ne']; ring
      _ ≤ quadratic * (1 + width ^ 2 / upper ^ 2) :=
        mul_le_mul_of_nonneg_left (add_le_add_right reciprocal 1) quadraticPositive.le
      _ = quadratic + linear ^ 2 * width ^ 2 / quadratic := by
        dsimp only [upper]
        field_simp [linearPositive.ne', quadraticPositive.ne']
      _ ≤ _ := le_max_right _ _
  have difference {x y : ℝ} (xPositive : 0 < x) (yPositive : 0 < y) :
      (x + width ^ 2 / x) - (y + width ^ 2 / y) = (x - y) * (1 - width ^ 2 / (x * y)) := by
    field_simp [xPositive.ne', yPositive.ne']; ring
  calc
    _ ≤ (width ^ 2 + radius ^ 2) * (linear / radius) :=
      mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_left _ _)) (by positivity)
    _ = linear * (radius + width ^ 2 / radius) := by
      field_simp [radiusPositive.ne']; ring
    _ ≤ _ := by
      by_cases right : width ^ 2 ≤ upper * radius
      · have second : 0 ≤ 1 - width ^ 2 / (upper * radius) :=
          sub_nonneg.mpr ((div_le_one (mul_pos upperPositive radiusPositive)).mpr right)
        have monotone : radius + width ^ 2 / radius ≤ upper + width ^ 2 / upper := by
          apply sub_nonneg.mp
          rw [difference upperPositive radiusPositive]
          exact mul_nonneg (sub_nonneg.mpr (le_of_not_ge high)) second
        calc
          _ ≤ linear * (upper + width ^ 2 / upper) := mul_le_mul_of_nonneg_left monotone linearPositive.le
          _ = quadratic + linear ^ 2 * width ^ 2 / quadratic := by
            dsimp only [upper]
            field_simp [linearPositive.ne', quadraticPositive.ne']
          _ ≤ _ := le_max_right _ _
      · have left : lower * radius ≤ width ^ 2 := by
          exact (mul_le_mul_of_nonneg_right ((lt_of_not_ge low).le.trans (lt_of_not_ge high).le)
            radiusPositive.le).trans (le_of_not_ge right)
        have second : 1 - width ^ 2 / (lower * radius) ≤ 0 :=
          sub_nonpos.mpr ((one_le_div (mul_pos lowerPositive radiusPositive)).mpr left)
        have monotone : radius + width ^ 2 / radius ≤ lower + width ^ 2 / lower := by
          apply sub_nonneg.mp
          rw [difference lowerPositive radiusPositive]
          exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (le_of_not_ge low)) second
        calc
          _ ≤ linear * (lower + width ^ 2 / lower) := mul_le_mul_of_nonneg_left monotone linearPositive.le
          _ = area * width ^ 2 + linear ^ 2 / area := by
            dsimp only [lower]
            field_simp [areaPositive.ne', linearPositive.ne']; ring
          _ ≤ _ := le_max_left _ _

def threeDecayPoissonSlope (area linear quadratic width : ℝ) : ℝ :=
  max (area * width ^ 2 + linear ^ 2 / area) (quadratic + linear ^ 2 * width ^ 2 / quadratic) / (2 * width)

theorem threeDecayEnvelope_le_poisson_fraction {area linear quadratic width : ℝ}
    (areaPositive : 0 < area) (linearPositive : 0 < linear) (quadraticPositive : 0 < quadratic)
    (widthPositive : 0 < width) (height : ℝ) :
    (if height = 0 then area else min area (min (linear / |height|) (quadratic / height ^ 2))) ≤
      2 * threeDecayPoissonSlope area linear quadratic width * (width / (width ^ 2 + height ^ 2)) := by
  have denominatorPositive : 0 < width ^ 2 + height ^ 2 := by positivity
  unfold threeDecayPoissonSlope
  rw [show 2 * (max (area * width ^ 2 + linear ^ 2 / area) (quadratic + linear ^ 2 * width ^ 2 / quadratic) /
      (2 * width)) * (width / (width ^ 2 + height ^ 2)) =
    max (area * width ^ 2 + linear ^ 2 / area) (quadratic + linear ^ 2 * width ^ 2 / quadratic) /
      (width ^ 2 + height ^ 2) by field_simp [widthPositive.ne']]
  apply (le_div_iff₀ denominatorPositive).mpr
  rw [mul_comm]
  exact three_decay_poisson_bound areaPositive linearPositive quadraticPositive width height


#print axioms threeDecayEnvelope_le_poisson_fraction

end
end ChenSections.MiddleRevised
