import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

namespace UnifiedSievePilot.SprintCentralIntegral

open MeasureTheory Set

noncomputable section

/-- First label at which an immediate rejection can occur on the current cell. -/
def continuationEnd (capacity left right : ℝ) : ℝ :=
  min right (max left (capacity / 3))

theorem left_le_continuationEnd {capacity left right : ℝ} (ordered : left ≤ right) :
    left ≤ continuationEnd capacity left right :=
  le_min ordered (le_max_left _ _)

theorem continuationEnd_le_right (capacity left right : ℝ) :
    continuationEnd capacity left right ≤ right :=
  min_le_left _ _

theorem continuationEnd_monotone (left right : ℝ) :
    Monotone (fun capacity => continuationEnd capacity left right) := by
  intro smaller larger ordered
  exact min_le_min_left _ (max_le_max_left _ (div_le_div_of_nonneg_right ordered (by norm_num)))

/-- The paper's exact singleton contribution on the rejected portion of a cell. -/
theorem integral_reciprocalSquare {left right : ℝ} (positive : 0 < left)
    (ordered : left ≤ right) :
    (∫ label in left..right, 1 / label ^ 2) = 1 / left - 1 / right := by
  have away : (0 : ℝ) ∉ uIcc left right := by
    rw [uIcc_of_le ordered]
    exact fun member => (not_le_of_gt positive) member.1
  rw [intervalIntegral.integral_congr
      (g := fun label : ℝ => label ^ (-2 : ℤ)) (fun label _ => by
        change 1 / label ^ 2 = label ^ (-((2 : ℕ) : ℤ))
        rw [zpow_neg, zpow_natCast, one_div]),
    integral_zpow (Or.inr ⟨by decide, away⟩)]
  norm_num [zpow_neg, one_div] <;> ring

/-- The upper rectangle only requires an actual bound throughout the continuation cell. -/
theorem continuationIntegral_le {left right bound : ℝ} (positive : 0 < left)
    (ordered : left ≤ right) (nonnegative : 0 ≤ bound) (response : ℝ → ℝ)
    (integrable : IntervalIntegrable (fun label => response label / label) volume left right)
    (bounded : ∀ label ∈ Icc left right, response label ≤ bound) :
    (∫ label in left..right, response label / label) ≤ (right - left) * bound / left := by
  calc
    _ ≤ ∫ _label in left..right, bound / left :=
      intervalIntegral.integral_mono_on ordered integrable intervalIntegrable_const
        (fun label member =>
          (div_le_div_of_nonneg_right (bounded label member) (positive.trans_le member.1).le).trans
            (div_le_div_of_nonneg_left nonnegative positive member.1))
    _ = _ := by rw [intervalIntegral.integral_const]; simp [smul_eq_mul, mul_div_assoc]

/-- A tested position has a continuation and an exactly integrable singleton tail. -/
theorem testedCell_le {capacity left right bound : ℝ} (positive : 0 < left)
    (ordered : left ≤ right) (nonnegative : 0 ≤ bound) (response : ℝ → ℝ)
    (integrable : IntervalIntegrable (fun label => response label / label) volume left
      (continuationEnd capacity left right))
    (bounded : ∀ label ∈ Icc left (continuationEnd capacity left right), response label ≤ bound) :
    (∫ label in left..continuationEnd capacity left right, response label / label) +
      (∫ label in continuationEnd capacity left right..right, 1 / label ^ 2) ≤
      (continuationEnd capacity left right - left) * bound / left +
        (1 / continuationEnd capacity left right - 1 / right) := by
  have endPositive := positive.trans_le (left_le_continuationEnd (capacity := capacity) ordered)
  rw [integral_reciprocalSquare endPositive
    (continuationEnd_le_right (capacity := capacity) (left := left) (right := right))]
  exact add_le_add
    (continuationIntegral_le positive (left_le_continuationEnd ordered) nonnegative response
      integrable bounded) le_rfl

private theorem continuationWidth_le {capacity lowerCapacity left right bound : ℝ}
    (capacityOrder : capacity ≤ lowerCapacity) (leftPositive : 0 < left)
    (boundNonnegative : 0 ≤ bound) :
    (continuationEnd capacity left right - left) * bound / left ≤
      (continuationEnd lowerCapacity left right - left) * bound / left :=
  div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right
      (sub_le_sub_right (continuationEnd_monotone left right capacityOrder) left) boundNonnegative)
    leftPositive.le

/-- The exterior marked integral uses the larger residual endpoint for the
continuation length and the smaller one for the opposite-parity envelope. -/
theorem testedContinuation_le {capacity upperCapacity left right bound : ℝ}
    (capacityOrder : capacity ≤ upperCapacity) (positive : 0 < left)
    (ordered : left ≤ right) (nonnegative : 0 ≤ bound) (response : ℝ → ℝ)
    (integrable : IntervalIntegrable (fun label => response label / label) volume left
      (continuationEnd capacity left right))
    (bounded : ∀ label ∈ Icc left (continuationEnd capacity left right), response label ≤ bound) :
    (∫ label in left..continuationEnd capacity left right, response label / label) ≤
      (continuationEnd upperCapacity left right - left) * bound / left := by
  exact (continuationIntegral_le positive (left_le_continuationEnd ordered) nonnegative response
    integrable bounded).trans (continuationWidth_le capacityOrder positive nonnegative)

#print axioms testedCell_le
#print axioms testedContinuation_le

end

end UnifiedSievePilot.SprintCentralIntegral
