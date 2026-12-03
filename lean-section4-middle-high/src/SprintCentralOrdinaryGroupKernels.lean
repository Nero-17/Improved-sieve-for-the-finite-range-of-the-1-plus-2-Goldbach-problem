import SprintCentralOrdinaryGroupCoordinates
import SprintTailDistributionAngularCompare

namespace UnifiedSievePilot

open Finset Real Set
open scoped BigOperators

open private sprintTailCoshRemainder_hasDerivAt sprintTailCoshRemainder_prime_hasDerivAt
  from SprintTailHyperbolic
open private tailCoshRemainder_mono from SprintTailDistributionAngularCompare

noncomputable section

theorem centralOrdinary_inverseGap_convex {left right location : ℝ} (positive : right < location) :
    ConvexOn ℝ (Icc left right) (fun charge => 1 / (location - charge)) := by
  refine ⟨convex_Icc _ _, ?_⟩
  intro x hx y hy a b aNonneg bNonneg sumOne
  simp only [smul_eq_mul]
  have positiveX : 0 < location - x := sub_pos.mpr (hx.2.trans_lt positive)
  have positiveY : 0 < location - y := sub_pos.mpr (hy.2.trans_lt positive)
  have blendPositive : 0 < a * (location - x) + b * (location - y) := by
    rcases eq_or_lt_of_le aNonneg with zero | nonzero
    · have bOne : b = 1 := by linarith
      simpa only [← zero, bOne, zero_mul, one_mul, zero_add] using positiveY
    · exact add_pos_of_pos_of_nonneg (mul_pos nonzero positiveX) (mul_nonneg bNonneg positiveY.le)
  have conversion : location - (a * x + b * y) = a * (location - x) + b * (location - y) := by
    calc
      _ = (a + b) * location - (a * x + b * y) := by rw [sumOne, one_mul]
      _ = _ := by ring
  rw [conversion]
  have difference :
      a * (1 / (location - x)) + b * (1 / (location - y)) -
        1 / (a * (location - x) + b * (location - y)) =
      a * b * (x - y)^2 /
        ((location - x) * (location - y) * (a * (location - x) + b * (location - y))) := by
    field_simp [positiveX.ne', positiveY.ne', blendPositive.ne']
    linear_combination ((a + b + 1) * (location - x) * (location - y)) * sumOne
  have nonnegative : 0 ≤ a * b * (x - y)^2 /
      ((location - x) * (location - y) * (a * (location - x) + b * (location - y))) := by positivity
  exact sub_nonneg.mp (difference.symm ▸ nonnegative)

theorem centralOrdinary_inverseGap_monotone {left right location : ℝ} (positive : right < location) :
    MonotoneOn (fun charge => 1 / (location - charge)) (Icc left right) := by
  intro x hx y hy comparison
  exact div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1)
    (sub_pos.mpr (hy.2.trans_lt positive)) (sub_le_sub_left comparison _)

theorem centralOrdinary_coshDeficit_convex {left right baseline : ℝ} :
    ConvexOn ℝ (Icc left right) (fun reciprocal => sprintTailCoshRemainder (baseline - reciprocal)) := by
  let value (x : ℝ) := sprintTailCoshRemainder (baseline - x)
  let slope (x : ℝ) := -(sinh (baseline - x) - (baseline - x))
  have mapDerivative (x : ℝ) : HasDerivAt (fun y : ℝ => baseline - y) (-1) x := by
    simpa only [id_eq] using (hasDerivAt_id x).const_sub baseline
  have first (x : ℝ) : HasDerivAt value (slope x) x := by
    convert (sprintTailCoshRemainder_hasDerivAt (baseline - x)).comp x (mapDerivative x) using 1
    · rfl
    · simp only [slope, mul_neg, mul_one]
  have second (x : ℝ) : HasDerivAt (deriv value) (cosh (baseline - x) - 1) x := by
    have formula : deriv value = slope := funext (fun y => (first y).deriv)
    rw [formula]
    convert ((sprintTailCoshRemainder_prime_hasDerivAt (baseline - x)).comp x (mapDerivative x)).neg using 1
    · rfl
    · simp only [mul_neg, mul_one, neg_neg]
  change ConvexOn ℝ (Icc left right) value
  apply convexOn_of_deriv2_nonneg (convex_Icc _ _)
  · exact fun x _ => (first x).continuousAt.continuousWithinAt
  · exact fun x _ => (first x).differentiableAt.differentiableWithinAt
  · exact fun x _ => (second x).differentiableAt.differentiableWithinAt
  · intro x _
    change 0 ≤ deriv (deriv value) x
    rw [(second x).deriv]
    exact sub_nonneg.mpr (one_le_cosh _)

theorem centralOrdinary_coshDeficit_antitone {left right baseline : ℝ} (positive : right ≤ baseline) :
    AntitoneOn (fun reciprocal => sprintTailCoshRemainder (baseline - reciprocal)) (Icc left right) := by
  intro x hx y hy comparison
  exact tailCoshRemainder_mono (sub_nonneg.mpr (hy.2.trans positive))
    (sub_nonneg.mpr (hx.2.trans positive)) (sub_le_sub_left comparison _)

theorem centralOrdinary_squareDeficit_convex {left right baseline : ℝ} :
    ConvexOn ℝ (Icc left right) (fun reciprocal => (baseline - reciprocal)^2) := by
  refine ⟨convex_Icc _ _, ?_⟩
  intro x hx y hy a b aNonneg bNonneg sumOne
  simp only [smul_eq_mul]
  have conversion : baseline - (a * x + b * y) = a * (baseline - x) + b * (baseline - y) := by
    calc
      _ = (a + b) * baseline - (a * x + b * y) := by rw [sumOne, one_mul]
      _ = _ := by ring
  rw [conversion]
  have difference :
      a * (baseline - x)^2 + b * (baseline - y)^2 -
        (a * (baseline - x) + b * (baseline - y))^2 = a * b * (x - y)^2 := by
    linear_combination -(a * (baseline - x)^2 + b * (baseline - y)^2) * sumOne
  have nonnegative : 0 ≤ a * b * (x - y)^2 := by positivity
  exact sub_nonneg.mp (difference.symm ▸ nonnegative)

theorem centralOrdinary_squareDeficit_antitone {left right baseline : ℝ} (positive : right ≤ baseline) :
    AntitoneOn (fun reciprocal => (baseline - reciprocal)^2) (Icc left right) := by
  intro x hx y hy comparison
  exact pow_le_pow_left₀ (sub_nonneg.mpr (hy.2.trans positive)) (sub_le_sub_left comparison _) 2

#print axioms centralOrdinary_inverseGap_convex
#print axioms centralOrdinary_coshDeficit_convex
#print axioms centralOrdinary_squareDeficit_convex

end
end UnifiedSievePilot

