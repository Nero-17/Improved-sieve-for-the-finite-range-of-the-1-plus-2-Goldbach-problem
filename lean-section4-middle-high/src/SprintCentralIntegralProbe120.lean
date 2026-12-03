import SprintCentralIntegralExact
import SprintCentralIntegralData481

namespace UnifiedSievePilot.SprintCentralIntegral

theorem rootArithmetic120 :
    SprintCentralIntegralData481.bounds.untested (endpointHeight 1) (endpointRootCapacity 1) ≤
      endpointRootBound 1 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem exteriorArithmetic120 :
    endpointExteriorTicks SprintCentralIntegralData481.bounds 1 ≤ endpointExteriorBound 1 := by
  decide +kernel

#print axioms rootArithmetic120
#print axioms exteriorArithmetic120

end UnifiedSievePilot.SprintCentralIntegral
