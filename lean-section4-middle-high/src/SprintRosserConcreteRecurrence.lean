import SprintRosserFiniteIntegral

namespace UnifiedSievePilot

open MeasureTheory Set
open scoped ENNReal

noncomputable section

private theorem exists_rosserDepth (capacity : ℝ) : ∃ depth : ℕ, 2 ≤ depth ∧ capacity ≤ (depth : ℝ) := by
  obtain ⟨depth, size⟩ := exists_nat_gt (max 2 capacity)
  have twoLe : (2 : ℝ) ≤ (depth : ℝ) := (le_max_left _ _).trans size.le
  exact ⟨depth, by exact_mod_cast twoLe, (le_max_right _ _).trans size.le⟩

/-- Full concrete recurrence for the first-rejection mass. The truncation
chosen for a capacity also works for every residual capacity in its integral. -/
theorem continuousFirstRejectionMass_recurrence (startsTested : Bool) (capacity top : ℝ) :
    continuousFirstRejectionMass startsTested capacity 1 top =
      ∫⁻ label in Icc (1 : ℝ) top,
        if startsTested then
          if capacity ≤ 3 * label then ENNReal.ofReal (1 / label ^ 2)
          else ENNReal.ofReal (1 / label) *
            continuousFirstRejectionMass false (capacity - label) 1 label
        else ENNReal.ofReal (1 / label) *
          continuousFirstRejectionMass true (capacity - label) 1 label := by
  obtain ⟨depth, twoLe, capacityLe⟩ := exists_rosserDepth capacity
  have depthFits : capacity ≤ ((depth + 1 : ℕ) : ℝ) + 1 := by push_cast; linarith
  rw [continuousFirstRejectionMass_eq_truncatedMass (depth + 1) startsTested capacity top
    (by omega) depthFits, rosserTruncatedMass]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with label membership
  have childFits : capacity - label ≤ (depth : ℝ) + 1 := by linarith only [capacityLe, membership.1]
  have child (phase : Bool) := continuousFirstRejectionMass_eq_truncatedMass depth phase
    (capacity - label) label twoLe childFits
  rw [child true, child false]

theorem continuousFirstRejectionMass_le_top (startsTested : Bool) (capacity : ℝ) {top : ℝ}
    (topLe : 1 ≤ top) : continuousFirstRejectionMass startsTested capacity 1 top ≤ ENNReal.ofReal top := by
  obtain ⟨depth, twoLe, capacityLe⟩ := exists_rosserDepth capacity
  rw [continuousFirstRejectionMass_eq_truncatedMass depth startsTested capacity top twoLe (by linarith)]
  exact rosserTruncatedMass_le_top depth startsTested capacity topLe

theorem continuousFirstRejectionMass_finite (startsTested : Bool) (capacity : ℝ) {top : ℝ}
    (topLe : 1 ≤ top) : continuousFirstRejectionMass startsTested capacity 1 top < ⊤ :=
  (continuousFirstRejectionMass_le_top startsTested capacity topLe).trans_lt ENNReal.ofReal_lt_top

#print axioms continuousFirstRejectionMass_recurrence
#print axioms continuousFirstRejectionMass_le_top
#print axioms continuousFirstRejectionMass_finite

end

end UnifiedSievePilot
