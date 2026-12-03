import SprintCentralIntegralExact
import SprintCentralIntegralData710

namespace UnifiedSievePilot.SprintCentralIntegral

theorem rootArithmetic165 :
    SprintCentralIntegralData710.bounds.untested (endpointHeight 3) (endpointRootCapacity 3) ≤
      endpointRootBound 3 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem exteriorArithmetic165 :
    endpointExteriorTicks SprintCentralIntegralData710.bounds 3 ≤ endpointExteriorBound 3 := by
  decide +kernel

#print axioms rootArithmetic165
#print axioms exteriorArithmetic165

end UnifiedSievePilot.SprintCentralIntegral
