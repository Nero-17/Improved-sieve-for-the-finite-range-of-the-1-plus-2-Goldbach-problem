import Mathlib.Tactic

namespace UnifiedSievePilot

/-- The actual optional-child coefficient has the displayed ℓ¹ mass after
the constant contributions are merged in the principal Fourier character. -/
theorem tail_optional_child_absolute_mass (count total : ℝ) :
    |1 - total| + (count - total) = 1 + count - 2 * min 1 total := by
  by_cases small : total ≤ 1
  · rw [abs_of_nonneg (sub_nonneg.mpr small), min_eq_right small]
    ring
  · have large : 1 ≤ total := le_of_lt (lt_of_not_ge small)
    rw [abs_of_nonpos (sub_nonpos.mpr large), min_eq_left large]
    ring

/-- Restoring an inactive potential child can only increase that absolute
mass when its local principal weight is between zero and one half. -/
theorem tail_optional_child_absolute_mass_restore {count total weight : ℝ}
    (weightNonnegative : 0 ≤ weight) (weightSmall : weight ≤ 1 / 2) :
    |1 - total| + (count - total) ≤
      |1 - (total + weight)| + ((count + 1) - (total + weight)) := by
  rw [tail_optional_child_absolute_mass, tail_optional_child_absolute_mass]
  have changeBound : min (1 : ℝ) (total + weight) ≤ min 1 total + weight := by
    by_cases small : total ≤ 1
    · rw [min_eq_right small]
      exact min_le_right _ _
    · rw [min_eq_left (le_of_lt (lt_of_not_ge small))]
      exact (min_le_left _ _).trans (by linarith only [weightNonnegative])
  linarith only [changeBound, weightSmall]

end UnifiedSievePilot

#print axioms UnifiedSievePilot.tail_optional_child_absolute_mass
#print axioms UnifiedSievePilot.tail_optional_child_absolute_mass_restore
