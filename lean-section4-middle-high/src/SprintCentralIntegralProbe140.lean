import SprintCentralIntegralExact
import SprintCentralIntegralData583

namespace UnifiedSievePilot.SprintCentralIntegral

theorem rootArithmetic140 :
    SprintCentralIntegralData583.bounds.untested (endpointHeight 2) (endpointRootCapacity 2) ≤
      endpointRootBound 2 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem exteriorArithmetic140 :
    endpointExteriorTicks SprintCentralIntegralData583.bounds 2 ≤ endpointExteriorBound 2 := by
  decide +kernel

#print axioms rootArithmetic140
#print axioms exteriorArithmetic140

end UnifiedSievePilot.SprintCentralIntegral
