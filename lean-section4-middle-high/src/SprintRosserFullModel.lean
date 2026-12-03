import SprintRosserConcreteRecurrence
import SprintRosserMass

namespace UnifiedSievePilot

open MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- The computational supremum model agrees with the full concrete measure.
For each fixed capacity the supremum is attained at a finite depth. -/
theorem continuousFirstRejectionMass_eq_recursiveMass (startsTested : Bool) (capacity top : ℝ) :
    continuousFirstRejectionMass startsTested capacity 1 top = rosserRecursiveMass startsTested capacity top := by
  obtain ⟨depth, large⟩ := exists_nat_gt (max (2 : ℝ) capacity)
  have twoLeReal : (2 : ℝ) ≤ depth := (le_max_left _ _).trans large.le
  have twoLe : 2 ≤ depth := by exact_mod_cast twoLeReal
  have capacityLe : capacity ≤ (depth : ℝ) := (le_max_right _ _).trans large.le
  have exactAt (number : ℕ) (numberLarge : depth ≤ number) :
      continuousFirstRejectionMass startsTested capacity 1 top =
        rosserTruncatedMass number startsTested capacity top := by
    have numberLargeReal : (depth : ℝ) ≤ (number : ℝ) := by exact_mod_cast numberLarge
    exact continuousFirstRejectionMass_eq_truncatedMass number startsTested capacity top
      (twoLe.trans numberLarge) (by linarith only [capacityLe, numberLargeReal])
  unfold rosserRecursiveMass
  apply le_antisymm
  · rw [exactAt depth le_rfl]
    exact le_iSup (fun number => rosserTruncatedMass number startsTested capacity top) depth
  · apply iSup_le
    intro number
    rw [exactAt (max depth number) (le_max_left _ _)]
    exact rosserTruncatedMass_mono_depth startsTested capacity top (le_max_right _ _)

theorem measurable_continuousFirstRejectionMass (startsTested : Bool) :
    Measurable (fun input : ℝ × ℝ => continuousFirstRejectionMass startsTested input.1 1 input.2) := by
  simp_rw [continuousFirstRejectionMass_eq_recursiveMass]
  exact measurable_rosserRecursiveMass startsTested

theorem continuousFirstRejectionMass_clamp (startsTested : Bool) (capacity top : ℝ) :
    continuousFirstRejectionMass startsTested capacity 1 top =
      continuousFirstRejectionMass startsTested (max 0 capacity) 1 top := by
  simp_rw [continuousFirstRejectionMass_eq_recursiveMass]
  exact rosserRecursiveMass_clamp startsTested capacity top

theorem continuousFirstRejectionMass_at_one (startsTested : Bool) (capacity : ℝ) :
    continuousFirstRejectionMass startsTested capacity 1 1 = 0 := by
  have empty (rank : ℕ) : continuousFirstRejectionDomain startsTested rank capacity 1 1 = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro labels membership
    have first := membership.1 0
    exact not_lt_of_ge first.1 first.2
  simp [continuousFirstRejectionMass, continuousFirstRejectionAtRank, empty]

#print axioms continuousFirstRejectionMass_eq_recursiveMass
#print axioms measurable_continuousFirstRejectionMass
#print axioms continuousFirstRejectionMass_clamp
#print axioms continuousFirstRejectionMass_at_one

end

end UnifiedSievePilot
