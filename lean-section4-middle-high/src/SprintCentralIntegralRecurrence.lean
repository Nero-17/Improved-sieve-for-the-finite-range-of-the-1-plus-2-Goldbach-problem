import SprintCentralIntegralCell

namespace UnifiedSievePilot.SprintCentralIntegral

open MeasureTheory Set

noncomputable section

/-- The two actual masses with labels scaled so that the smallest label is one.
The recursion is stated in integral form to include the discontinuous test threshold. -/
structure FirstRejectionMass where
  untested : ℝ → ℝ → ℝ
  tested : ℝ → ℝ → ℝ
  untested_one : ∀ capacity, untested capacity 1 = 0
  tested_one : ∀ capacity, tested capacity 1 = 0
  untested_capacity : ∀ top, 1 ≤ top → Antitone (fun capacity => untested capacity top)
  tested_capacity : ∀ top, 1 ≤ top → Antitone (fun capacity => tested capacity top)
  untested_top : ∀ capacity, MonotoneOn (untested capacity) (Ici 1)
  tested_top : ∀ capacity, MonotoneOn (tested capacity) (Ici 1)
  untested_clamp : ∀ capacity top, 1 ≤ top →
    untested capacity top = untested (max 0 capacity) top
  tested_clamp : ∀ capacity top, 1 ≤ top →
    tested capacity top = tested (max 0 capacity) top
  untested_integrable : ∀ capacity left right, 1 ≤ left → left ≤ right →
    IntervalIntegrable (fun label => tested (capacity - label) label / label) volume left right
  tested_integrable : ∀ capacity left right, 1 ≤ left → left ≤ right →
    IntervalIntegrable (fun label => untested (capacity - label) label / label) volume left
      (continuationEnd capacity left right)
  untested_step : ∀ capacity left right, 1 ≤ left → left ≤ right →
    untested capacity right = untested capacity left +
      ∫ label in left..right, tested (capacity - label) label / label
  tested_step : ∀ capacity left right, 1 ≤ left → left ≤ right →
    tested capacity right = tested capacity left +
      (∫ label in left..continuationEnd capacity left right, untested (capacity - label) label / label) +
      (∫ label in continuationEnd capacity left right..right, 1 / label ^ 2)

namespace FirstRejectionMass

theorem untested_nonneg (mass : FirstRejectionMass) (capacity : ℝ) {top : ℝ}
    (topLower : 1 ≤ top) : 0 ≤ mass.untested capacity top := by
  rw [← mass.untested_one capacity]
  exact mass.untested_top capacity (Set.mem_Ici.mpr (le_refl (1 : ℝ)))
    (Set.mem_Ici.mpr topLower) topLower

theorem tested_nonneg (mass : FirstRejectionMass) (capacity : ℝ) {top : ℝ}
    (topLower : 1 ≤ top) : 0 ≤ mass.tested capacity top := by
  rw [← mass.tested_one capacity]
  exact mass.tested_top capacity (Set.mem_Ici.mpr (le_refl (1 : ℝ)))
    (Set.mem_Ici.mpr topLower) topLower

/-- The same corner controls every point of an untested rectangle. -/
theorem tested_corner (mass : FirstRejectionMass) {capacity lowerCapacity label right : ℝ}
    (capacityLower : lowerCapacity ≤ capacity) (labelLower : 1 ≤ label)
    (labelUpper : label ≤ right) :
    mass.tested (capacity - label) label ≤ mass.tested (max 0 (lowerCapacity - right)) right := by
  have topLower := labelLower.trans labelUpper
  rw [← mass.tested_clamp (lowerCapacity - right) right topLower]
  exact (mass.tested_top (capacity - label) labelLower topLower labelUpper).trans
    (mass.tested_capacity right topLower (sub_le_sub capacityLower labelUpper))

theorem untested_corner (mass : FirstRejectionMass) {capacity lowerCapacity label right : ℝ}
    (capacityLower : lowerCapacity ≤ capacity) (labelLower : 1 ≤ label)
    (labelUpper : label ≤ right) :
    mass.untested (capacity - label) label ≤ mass.untested (max 0 (lowerCapacity - right)) right := by
  have topLower := labelLower.trans labelUpper
  rw [← mass.untested_clamp (lowerCapacity - right) right topLower]
  exact (mass.untested_top (capacity - label) labelLower topLower labelUpper).trans
    (mass.untested_capacity right topLower (sub_le_sub capacityLower labelUpper))

theorem untested_step_le (mass : FirstRejectionMass) (capacity : ℝ) {left right testedBound : ℝ}
    (leftLower : 1 ≤ left) (ordered : left ≤ right)
    (testedUpper : mass.tested (max 0 (capacity - right)) right ≤ testedBound) :
    mass.untested capacity right ≤ mass.untested capacity left +
      (right - left) * testedBound / left := by
  rw [mass.untested_step capacity left right leftLower ordered]
  apply add_le_add le_rfl
  refine continuationIntegral_le (zero_lt_one.trans_le leftLower) ordered
    ((mass.tested_nonneg _ (leftLower.trans ordered)).trans testedUpper) _
    (mass.untested_integrable capacity left right leftLower ordered) ?_
  intro label member
  exact (mass.tested_corner le_rfl (leftLower.trans member.1) member.2).trans testedUpper

theorem tested_step_le (mass : FirstRejectionMass) (capacity : ℝ) {left right untestedBound : ℝ}
    (leftLower : 1 ≤ left) (ordered : left ≤ right)
    (untestedUpper : mass.untested (max 0 (capacity - right)) right ≤ untestedBound) :
    mass.tested capacity right ≤ mass.tested capacity left +
      (continuationEnd capacity left right - left) * untestedBound / left +
      (1 / continuationEnd capacity left right - 1 / right) := by
  rw [mass.tested_step capacity left right leftLower ordered]
  have step := testedCell_le (capacity := capacity) (zero_lt_one.trans_le leftLower) ordered
    ((mass.untested_nonneg _ (leftLower.trans ordered)).trans untestedUpper)
    (fun label => mass.untested (capacity - label) label)
    (mass.tested_integrable capacity left right leftLower ordered)
    (fun label member =>
      (mass.untested_corner le_rfl (leftLower.trans member.1)
        (member.2.trans (continuationEnd_le_right (capacity := capacity) (left := left) (right := right)))).trans untestedUpper)
  linarith only [step]

/-- Continuation from a tested position in a residual-capacity cell.
This is the real inequality underlying the array named `xu`. -/
theorem tested_extraIntegral_le (mass : FirstRejectionMass)
    {lowerCapacity capacity upperCapacity left right untestedBound : ℝ}
    (capacityLower : lowerCapacity ≤ capacity) (capacityUpper : capacity ≤ upperCapacity)
    (leftLower : 1 ≤ left) (ordered : left ≤ right)
    (untestedUpper : mass.untested (max 0 (lowerCapacity - right)) right ≤ untestedBound) :
    (∫ label in left..continuationEnd capacity left right, mass.untested (capacity - label) label / label) ≤
      (continuationEnd upperCapacity left right - left) * untestedBound / left := by
  refine testedContinuation_le capacityUpper (zero_lt_one.trans_le leftLower) ordered
    ((mass.untested_nonneg _ (leftLower.trans ordered)).trans untestedUpper)
    (fun label => mass.untested (capacity - label) label)
    (mass.tested_integrable capacity left right leftLower ordered) ?_
  intro label member
  exact (mass.untested_corner capacityLower (leftLower.trans member.1)
    (member.2.trans (continuationEnd_le_right (capacity := capacity) (left := left) (right := right)))).trans untestedUpper

end FirstRejectionMass

/-- The ordinary principal stated in the paper, before the other error charges. -/
def continuousPrincipal (lowerMass upperMass : ℝ → ℝ → ℝ) (cutoff : ℝ) : ℝ :=
  1 - lowerMass ((19 / 40) / ((3 / 32) * cutoff)) (1 / cutoff) / cutoff -
    (1 / 2) * ∫ x in (3 / 32 : ℝ)..(21 / 80 : ℝ),
      (1 + upperMass ((19 / 40 - x) / ((3 / 32) * cutoff)) (1 / cutoff) / cutoff) / x

#print axioms FirstRejectionMass.untested_step_le
#print axioms FirstRejectionMass.tested_step_le
#print axioms FirstRejectionMass.tested_extraIntegral_le

end

end UnifiedSievePilot.SprintCentralIntegral
