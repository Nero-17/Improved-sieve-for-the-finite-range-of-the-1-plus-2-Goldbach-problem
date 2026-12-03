import SprintCentralOrdinaryEarlyFrozenTable
import SprintCentralOrdinaryEarlyCachedChecks

namespace UnifiedSievePilot

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem centralEarlyFrozenFifthRow1 :
    centralEarlyCachedRowCheck (centralEarlyFrozenFifthBand[0]'(by decide)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem centralEarlyFrozenFifthRow2 :
    centralEarlyCachedRowCheck (centralEarlyFrozenFifthBand[1]'(by decide)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem centralEarlyFrozenFifthRow3 :
    centralEarlyCachedRowCheck (centralEarlyFrozenFifthBand[2]'(by decide)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem centralEarlyFrozenFifthRow4 :
    centralEarlyCachedRowCheck (centralEarlyFrozenFifthBand[3]'(by decide)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem centralEarlyFrozenFifthRow5 :
    centralEarlyCachedRowCheck (centralEarlyFrozenFifthBand[4]'(by decide)) = true := by
  decide +kernel

theorem centralEarlyFrozenFifthBand_checked :
    centralEarlyFrozenFifthBand.all centralEarlyCachedRowCheck = true := by
  apply List.all_eq_true.mpr
  intro row member
  simp only [centralEarlyFrozenFifthBand, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl
  · exact centralEarlyFrozenFifthRow1
  · exact centralEarlyFrozenFifthRow2
  · exact centralEarlyFrozenFifthRow3
  · exact centralEarlyFrozenFifthRow4
  · exact centralEarlyFrozenFifthRow5

#print axioms centralEarlyFrozenFifthBand_checked

end UnifiedSievePilot
