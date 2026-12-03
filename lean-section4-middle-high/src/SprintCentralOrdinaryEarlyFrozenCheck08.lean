import SprintCentralOrdinaryEarlyFrozenTable
import SprintCentralOrdinaryEarlyCachedChecks

namespace UnifiedSievePilot

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem centralEarlyFrozenEighthRow1 :
    centralEarlyCachedRowCheck (centralEarlyFrozenEighthBand[0]'(by decide)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem centralEarlyFrozenEighthRow2 :
    centralEarlyCachedRowCheck (centralEarlyFrozenEighthBand[1]'(by decide)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem centralEarlyFrozenEighthRow3 :
    centralEarlyCachedRowCheck (centralEarlyFrozenEighthBand[2]'(by decide)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem centralEarlyFrozenEighthRow4 :
    centralEarlyCachedRowCheck (centralEarlyFrozenEighthBand[3]'(by decide)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem centralEarlyFrozenEighthRow5 :
    centralEarlyCachedRowCheck (centralEarlyFrozenEighthBand[4]'(by decide)) = true := by
  decide +kernel

theorem centralEarlyFrozenEighthBand_checked :
    centralEarlyFrozenEighthBand.all centralEarlyCachedRowCheck = true := by
  apply List.all_eq_true.mpr
  intro row member
  simp only [centralEarlyFrozenEighthBand, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl
  · exact centralEarlyFrozenEighthRow1
  · exact centralEarlyFrozenEighthRow2
  · exact centralEarlyFrozenEighthRow3
  · exact centralEarlyFrozenEighthRow4
  · exact centralEarlyFrozenEighthRow5

#print axioms centralEarlyFrozenEighthBand_checked

end UnifiedSievePilot
