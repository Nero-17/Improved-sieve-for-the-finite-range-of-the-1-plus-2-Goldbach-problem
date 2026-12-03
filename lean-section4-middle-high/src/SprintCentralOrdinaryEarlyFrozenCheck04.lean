import SprintCentralOrdinaryEarlyFrozenTable
import SprintCentralOrdinaryEarlyCachedChecks

namespace UnifiedSievePilot

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem centralEarlyFrozenFourthRow1 :
    centralEarlyCachedRowCheck (centralEarlyFrozenFourthBand[0]'(by decide)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem centralEarlyFrozenFourthRow2 :
    centralEarlyCachedRowCheck (centralEarlyFrozenFourthBand[1]'(by decide)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem centralEarlyFrozenFourthRow3 :
    centralEarlyCachedRowCheck (centralEarlyFrozenFourthBand[2]'(by decide)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem centralEarlyFrozenFourthRow4 :
    centralEarlyCachedRowCheck (centralEarlyFrozenFourthBand[3]'(by decide)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem centralEarlyFrozenFourthRow5 :
    centralEarlyCachedRowCheck (centralEarlyFrozenFourthBand[4]'(by decide)) = true := by
  decide +kernel

theorem centralEarlyFrozenFourthBand_checked :
    centralEarlyFrozenFourthBand.all centralEarlyCachedRowCheck = true := by
  apply List.all_eq_true.mpr
  intro row member
  simp only [centralEarlyFrozenFourthBand, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl
  · exact centralEarlyFrozenFourthRow1
  · exact centralEarlyFrozenFourthRow2
  · exact centralEarlyFrozenFourthRow3
  · exact centralEarlyFrozenFourthRow4
  · exact centralEarlyFrozenFourthRow5

#print axioms centralEarlyFrozenFourthBand_checked

end UnifiedSievePilot
