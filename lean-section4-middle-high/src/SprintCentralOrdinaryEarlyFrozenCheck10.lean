import SprintCentralOrdinaryEarlyFrozenTable
import SprintCentralOrdinaryEarlyCachedChecks

namespace UnifiedSievePilot

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem centralEarlyFrozenTenthRow1 :
    centralEarlyCachedRowCheck (centralEarlyFrozenTenthBand[0]'(by decide)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem centralEarlyFrozenTenthRow2 :
    centralEarlyCachedRowCheck (centralEarlyFrozenTenthBand[1]'(by decide)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem centralEarlyFrozenTenthRow3 :
    centralEarlyCachedRowCheck (centralEarlyFrozenTenthBand[2]'(by decide)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem centralEarlyFrozenTenthRow4 :
    centralEarlyCachedRowCheck (centralEarlyFrozenTenthBand[3]'(by decide)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem centralEarlyFrozenTenthRow5 :
    centralEarlyCachedRowCheck (centralEarlyFrozenTenthBand[4]'(by decide)) = true := by
  decide +kernel

theorem centralEarlyFrozenTenthBand_checked :
    centralEarlyFrozenTenthBand.all centralEarlyCachedRowCheck = true := by
  apply List.all_eq_true.mpr
  intro row member
  simp only [centralEarlyFrozenTenthBand, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl
  · exact centralEarlyFrozenTenthRow1
  · exact centralEarlyFrozenTenthRow2
  · exact centralEarlyFrozenTenthRow3
  · exact centralEarlyFrozenTenthRow4
  · exact centralEarlyFrozenTenthRow5

#print axioms centralEarlyFrozenTenthBand_checked

end UnifiedSievePilot
