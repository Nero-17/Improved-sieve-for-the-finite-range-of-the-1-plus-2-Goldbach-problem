import SprintCentralIntegralExact
import SprintCentralIntegralData405

namespace UnifiedSievePilot.SprintCentralIntegral

theorem rootArithmetic105 :
    SprintCentralIntegralData405.bounds.untested (endpointHeight 0) (endpointRootCapacity 0) ≤
      endpointRootBound 0 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem exteriorArithmetic105 :
    endpointExteriorTicks SprintCentralIntegralData405.bounds 0 ≤ endpointExteriorBound 0 := by
  decide +kernel

#print axioms rootArithmetic105
#print axioms exteriorArithmetic105

end UnifiedSievePilot.SprintCentralIntegral
