import SprintCentralOrdinaryEarlyFrozenTable
import SprintCentralOrdinaryEarlyCachedChecks

namespace UnifiedSievePilot

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem centralEarlyFrozenThirdRow1 :
    centralEarlyCachedRowCheck (centralEarlyFrozenThirdBand[0]'(by decide)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem centralEarlyFrozenThirdRow2 :
    centralEarlyCachedRowCheck (centralEarlyFrozenThirdBand[1]'(by decide)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem centralEarlyFrozenThirdRow3 :
    centralEarlyCachedRowCheck (centralEarlyFrozenThirdBand[2]'(by decide)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem centralEarlyFrozenThirdRow4 :
    centralEarlyCachedRowCheck (centralEarlyFrozenThirdBand[3]'(by decide)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem centralEarlyFrozenThirdRow5 :
    centralEarlyCachedRowCheck (centralEarlyFrozenThirdBand[4]'(by decide)) = true := by
  decide +kernel

theorem centralEarlyFrozenThirdBand_checked :
    centralEarlyFrozenThirdBand.all centralEarlyCachedRowCheck = true := by
  apply List.all_eq_true.mpr
  intro row member
  simp only [centralEarlyFrozenThirdBand, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl
  · exact centralEarlyFrozenThirdRow1
  · exact centralEarlyFrozenThirdRow2
  · exact centralEarlyFrozenThirdRow3
  · exact centralEarlyFrozenThirdRow4
  · exact centralEarlyFrozenThirdRow5

#print axioms centralEarlyFrozenThirdBand_checked

end UnifiedSievePilot
