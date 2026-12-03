import SprintCentralIntegralRows
import Mathlib.Tactic

namespace UnifiedSievePilot.SprintCentralIntegral

theorem gridCellChecked_of_block {mesh unit firstHeight heightCount firstCapacity capacityCount
    height capacity : ℕ} {data : NaturalBounds}
    (certificate : gridBlockChecked mesh unit data firstHeight heightCount firstCapacity capacityCount = true)
    (heightLower : firstHeight ≤ height) (heightUpper : height < firstHeight + heightCount)
    (capacityLower : firstCapacity ≤ capacity) (capacityUpper : capacity < firstCapacity + capacityCount) :
    gridCellChecked mesh unit data height capacity = true := by
  unfold gridBlockChecked at certificate
  have rows := List.all_eq_true.mp certificate (height - firstHeight)
    (List.mem_range.mpr (by omega))
  have cells := List.all_eq_true.mp rows (capacity - firstCapacity)
    (List.mem_range.mpr (by omega))
  simpa only [show firstHeight + (height - firstHeight) = height by omega,
    show firstCapacity + (capacity - firstCapacity) = capacity by omega] using cells

private theorem gridCellChecked_congr {mesh unit height capacity : ℕ} {localData globalData : NaturalBounds}
    (previous : ∀ index, localData.untested (height - 1) index = globalData.untested (height - 1) index ∧
      localData.tested (height - 1) index = globalData.tested (height - 1) index ∧
      localData.extra (height - 1) index = globalData.extra (height - 1) index)
    (current : ∀ index, localData.untested height index = globalData.untested height index ∧
      localData.tested height index = globalData.tested height index ∧
      localData.extra height index = globalData.extra height index) :
    gridCellChecked mesh unit localData height capacity = gridCellChecked mesh unit globalData height capacity := by
  simp only [gridCellChecked, (previous capacity).1, (previous capacity).2.1, (previous capacity).2.2,
    (current capacity).1, (current capacity).2.1, (current capacity).2.2,
    (current (capacity - height)).1, (current (capacity - height)).2.1]

theorem gridCellChecked_rows_congr {mesh unit height capacity : ℕ} {localData globalData : ℕ → NaturalBounds}
    (previous : localData (height - 1) = globalData (height - 1))
    (current : localData height = globalData height) :
    gridCellChecked mesh unit (rowsByHeight localData) height capacity =
      gridCellChecked mesh unit (rowsByHeight globalData) height capacity := by
  apply gridCellChecked_congr
  · intro index
    simp [rowsByHeight, previous]
  · intro index
    simp [rowsByHeight, current]

#print axioms gridCellChecked_of_block
#print axioms gridCellChecked_rows_congr

end UnifiedSievePilot.SprintCentralIntegral
