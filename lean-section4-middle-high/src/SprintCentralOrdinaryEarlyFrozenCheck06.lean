import SprintCentralOrdinaryEarlyFrozenTable
import SprintCentralOrdinaryEarlyCachedChecks

namespace UnifiedSievePilot

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem centralEarlyFrozenSixthRow1 :
    centralEarlyCachedRowCheck (centralEarlyFrozenSixthBand[0]'(by decide)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem centralEarlyFrozenSixthRow2 :
    centralEarlyCachedRowCheck (centralEarlyFrozenSixthBand[1]'(by decide)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem centralEarlyFrozenSixthRow3 :
    centralEarlyCachedRowCheck (centralEarlyFrozenSixthBand[2]'(by decide)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem centralEarlyFrozenSixthRow4 :
    centralEarlyCachedRowCheck (centralEarlyFrozenSixthBand[3]'(by decide)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem centralEarlyFrozenSixthRow5 :
    centralEarlyCachedRowCheck (centralEarlyFrozenSixthBand[4]'(by decide)) = true := by
  decide +kernel

theorem centralEarlyFrozenSixthBand_checked :
    centralEarlyFrozenSixthBand.all centralEarlyCachedRowCheck = true := by
  apply List.all_eq_true.mpr
  intro row member
  simp only [centralEarlyFrozenSixthBand, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl
  · exact centralEarlyFrozenSixthRow1
  · exact centralEarlyFrozenSixthRow2
  · exact centralEarlyFrozenSixthRow3
  · exact centralEarlyFrozenSixthRow4
  · exact centralEarlyFrozenSixthRow5

#print axioms centralEarlyFrozenSixthBand_checked

end UnifiedSievePilot
