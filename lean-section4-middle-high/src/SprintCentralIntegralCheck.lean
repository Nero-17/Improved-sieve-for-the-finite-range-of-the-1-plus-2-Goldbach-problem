import SprintCentralIntegralExtra

namespace UnifiedSievePilot.SprintCentralIntegral

theorem gridCertificate_of_checked {mesh heightLimit capacityLimit unit : ℕ}
    (data : NaturalBounds)
    (checked : ∀ height, mesh < height → height ≤ heightLimit →
      ∀ capacity, capacity ≤ capacityLimit → gridCellChecked mesh unit data height capacity = true) :
    NaturalUpperGrid mesh heightLimit capacityLimit unit data.untested data.tested ∧
      NaturalExtraGrid mesh heightLimit capacityLimit data.untested data.extra := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_⟩⟩
  · intro height above inside capacity within
    have cell := checked height above inside capacity within
    simp only [gridCellChecked, Bool.and_eq_true, decide_eq_true_eq] at cell
    exact cell.1.1
  · intro height above inside capacity within rejects
    have cell := checked height above inside capacity within
    simp only [gridCellChecked, Bool.and_eq_true, decide_eq_true_eq, if_pos rejects] at cell
    exact cell.1.2
  · intro height above inside capacity within accepts
    have cell := checked height above inside capacity within
    simp only [gridCellChecked, Bool.and_eq_true, decide_eq_true_eq, if_neg (not_lt_of_ge accepts)] at cell
    dsimp only
    simpa only [Nat.add_assoc] using cell.1.2
  · intro height above inside capacity within
    have cell := checked height above inside capacity within
    simp only [gridCellChecked, Bool.and_eq_true, decide_eq_true_eq] at cell
    exact cell.2

#print axioms gridCertificate_of_checked

end UnifiedSievePilot.SprintCentralIntegral
