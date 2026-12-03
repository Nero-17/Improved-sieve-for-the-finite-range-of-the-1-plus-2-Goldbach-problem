import SprintCentralOrdinaryEarlyFrozenTable
import SprintCentralOrdinaryEarlyCachedChecks

namespace UnifiedSievePilot

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem centralEarlyFrozenSecondRow1 :
    centralEarlyCachedRowCheck (centralEarlyFrozenSecondBand[0]'(by decide)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem centralEarlyFrozenSecondRow2 :
    centralEarlyCachedRowCheck (centralEarlyFrozenSecondBand[1]'(by decide)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem centralEarlyFrozenSecondRow3 :
    centralEarlyCachedRowCheck (centralEarlyFrozenSecondBand[2]'(by decide)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem centralEarlyFrozenSecondRow4 :
    centralEarlyCachedRowCheck (centralEarlyFrozenSecondBand[3]'(by decide)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem centralEarlyFrozenSecondRow5 :
    centralEarlyCachedRowCheck (centralEarlyFrozenSecondBand[4]'(by decide)) = true := by
  decide +kernel

theorem centralEarlyFrozenSecondBand_checked :
    centralEarlyFrozenSecondBand.all centralEarlyCachedRowCheck = true := by
  apply List.all_eq_true.mpr
  intro row member
  simp only [centralEarlyFrozenSecondBand, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl
  · exact centralEarlyFrozenSecondRow1
  · exact centralEarlyFrozenSecondRow2
  · exact centralEarlyFrozenSecondRow3
  · exact centralEarlyFrozenSecondRow4
  · exact centralEarlyFrozenSecondRow5

#print axioms centralEarlyFrozenSecondBand_checked

end UnifiedSievePilot
