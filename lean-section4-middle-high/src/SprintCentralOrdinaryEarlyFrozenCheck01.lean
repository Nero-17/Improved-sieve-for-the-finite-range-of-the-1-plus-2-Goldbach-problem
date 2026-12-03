import SprintCentralOrdinaryEarlyFrozenTable
import SprintCentralOrdinaryEarlyCachedChecks

namespace UnifiedSievePilot

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem centralEarlyFrozenFirstBand_checked :
    centralEarlyFrozenFirstBand.all centralEarlyCachedRowCheck = true := by
  simp only [centralEarlyFrozenFirstBand, List.all_cons, List.all_nil, Bool.and_true]
  rw [centralEarlyCachedFirstRow, Bool.true_and]
  decide +kernel

#print axioms centralEarlyFrozenFirstBand_checked

end UnifiedSievePilot
