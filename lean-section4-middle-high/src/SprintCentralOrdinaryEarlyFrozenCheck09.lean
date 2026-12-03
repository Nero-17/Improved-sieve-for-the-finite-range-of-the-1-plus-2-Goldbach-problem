import SprintCentralOrdinaryEarlyFrozenTable
import SprintCentralOrdinaryEarlyCachedChecks

namespace UnifiedSievePilot

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem centralEarlyFrozenNinthRow1 :
    centralEarlyCachedRowCheck (centralEarlyFrozenNinthBand[0]'(by decide)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem centralEarlyFrozenNinthRow2 :
    centralEarlyCachedRowCheck (centralEarlyFrozenNinthBand[1]'(by decide)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem centralEarlyFrozenNinthRow3 :
    centralEarlyCachedRowCheck (centralEarlyFrozenNinthBand[2]'(by decide)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem centralEarlyFrozenNinthRow4 :
    centralEarlyCachedRowCheck (centralEarlyFrozenNinthBand[3]'(by decide)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem centralEarlyFrozenNinthRow5 :
    centralEarlyCachedRowCheck (centralEarlyFrozenNinthBand[4]'(by decide)) = true := by
  decide +kernel

theorem centralEarlyFrozenNinthBand_checked :
    centralEarlyFrozenNinthBand.all centralEarlyCachedRowCheck = true := by
  apply List.all_eq_true.mpr
  intro row member
  simp only [centralEarlyFrozenNinthBand, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl
  · exact centralEarlyFrozenNinthRow1
  · exact centralEarlyFrozenNinthRow2
  · exact centralEarlyFrozenNinthRow3
  · exact centralEarlyFrozenNinthRow4
  · exact centralEarlyFrozenNinthRow5

#print axioms centralEarlyFrozenNinthBand_checked

end UnifiedSievePilot
