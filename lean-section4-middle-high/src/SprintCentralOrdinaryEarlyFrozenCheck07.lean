import SprintCentralOrdinaryEarlyFrozenTable
import SprintCentralOrdinaryEarlyCachedChecks

namespace UnifiedSievePilot

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem centralEarlyFrozenSeventhRow1 :
    centralEarlyCachedRowCheck (centralEarlyFrozenSeventhBand[0]'(by decide)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem centralEarlyFrozenSeventhRow2 :
    centralEarlyCachedRowCheck (centralEarlyFrozenSeventhBand[1]'(by decide)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem centralEarlyFrozenSeventhRow3 :
    centralEarlyCachedRowCheck (centralEarlyFrozenSeventhBand[2]'(by decide)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem centralEarlyFrozenSeventhRow4 :
    centralEarlyCachedRowCheck (centralEarlyFrozenSeventhBand[3]'(by decide)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem centralEarlyFrozenSeventhRow5 :
    centralEarlyCachedRowCheck (centralEarlyFrozenSeventhBand[4]'(by decide)) = true := by
  decide +kernel

theorem centralEarlyFrozenSeventhBand_checked :
    centralEarlyFrozenSeventhBand.all centralEarlyCachedRowCheck = true := by
  apply List.all_eq_true.mpr
  intro row member
  simp only [centralEarlyFrozenSeventhBand, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl
  · exact centralEarlyFrozenSeventhRow1
  · exact centralEarlyFrozenSeventhRow2
  · exact centralEarlyFrozenSeventhRow3
  · exact centralEarlyFrozenSeventhRow4
  · exact centralEarlyFrozenSeventhRow5

#print axioms centralEarlyFrozenSeventhBand_checked

end UnifiedSievePilot
