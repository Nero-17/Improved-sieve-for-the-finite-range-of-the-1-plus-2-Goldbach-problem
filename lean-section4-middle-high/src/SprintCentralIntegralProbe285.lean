import SprintCentralIntegralExact
import SprintCentralIntegralData1319

namespace UnifiedSievePilot.SprintCentralIntegral

theorem rootArithmetic285 :
    SprintCentralIntegralData1319.bounds.untested (endpointHeight 5) (endpointRootCapacity 5) ≤
      endpointRootBound 5 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem exteriorArithmetic285 :
    endpointExteriorTicks SprintCentralIntegralData1319.bounds 5 ≤ endpointExteriorBound 5 := by
  decide +kernel

#print axioms rootArithmetic285
#print axioms exteriorArithmetic285

end UnifiedSievePilot.SprintCentralIntegral
