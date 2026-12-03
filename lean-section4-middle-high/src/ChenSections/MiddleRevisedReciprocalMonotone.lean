import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Real

namespace ChenSections.MiddleRevised

/-- The upper-endpoint estimate decreases with the starting logarithm. -/
theorem schoenfeld_reciprocal_charge_antitone {left right : ℝ}
    (nonnegative : 0 ≤ left) (ordered : left ≤ right) :
    (3 * right + 6) * exp (-right / 2) / (8 * π) ≤
      (3 * left + 6) * exp (-left / 2) / (8 * π) := by
  have positiveCoefficient : 0 ≤ 3 * left + 6 := by linarith
  have linearBound : 3 * right + 6 ≤ (3 * left + 6) * (1 + (right - left) / 2) := by
    nlinarith only [mul_nonneg nonnegative (sub_nonneg.mpr ordered)]
  have exponentialBound : (3 * left + 6) * (1 + (right - left) / 2) ≤
      (3 * left + 6) * exp ((right - left) / 2) := by
    apply mul_le_mul_of_nonneg_left _ positiveCoefficient
    simpa only [add_comm] using add_one_le_exp ((right - left) / 2)
  apply div_le_div_of_nonneg_right _ (by positivity)
  calc
    _ ≤ ((3 * left + 6) * exp ((right - left) / 2)) * exp (-right / 2) :=
      mul_le_mul_of_nonneg_right (linearBound.trans exponentialBound) (exp_pos _).le
    _ = _ := by
      rw [mul_assoc, ← exp_add, show (right - left) / 2 + -right / 2 = -left / 2 by ring]

/-- The lower-endpoint charge from the finite theta estimate decreases
with the starting logarithm. -/
theorem finite_reciprocal_charge_antitone {left right : ℝ}
    (positive : 0 < left) (ordered : left ≤ right) :
    1.95 * exp (-right / 2) / right ≤ 1.95 * exp (-left / 2) / left := by
  have expOrder : exp (-right / 2) ≤ exp (-left / 2) := exp_le_exp.mpr (by linarith)
  have numeratorOrder := mul_le_mul_of_nonneg_left expOrder (by norm_num : (0 : ℝ) ≤ 1.95)
  exact (div_le_div_of_nonneg_right numeratorOrder (positive.trans_le ordered).le).trans
    (div_le_div_of_nonneg_left (by positivity) positive ordered)

#print axioms schoenfeld_reciprocal_charge_antitone
#print axioms finite_reciprocal_charge_antitone

end ChenSections.MiddleRevised
