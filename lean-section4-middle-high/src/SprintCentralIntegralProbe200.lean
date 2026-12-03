import SprintCentralIntegralExact
import SprintCentralIntegralData887

namespace UnifiedSievePilot.SprintCentralIntegral

theorem rootArithmetic200 :
    SprintCentralIntegralData887.bounds.untested (endpointHeight 4) (endpointRootCapacity 4) ≤
      endpointRootBound 4 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem exteriorArithmetic200 :
    endpointExteriorTicks SprintCentralIntegralData887.bounds 4 ≤ endpointExteriorBound 4 := by
  decide +kernel

#print axioms rootArithmetic200
#print axioms exteriorArithmetic200

end UnifiedSievePilot.SprintCentralIntegral
