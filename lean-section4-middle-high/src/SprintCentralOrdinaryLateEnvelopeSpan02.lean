import SprintCentralOrdinaryLateEnvelopeGeometry

namespace UnifiedSievePilot

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem directedChecks : centralLateAPSpanChecked false 122 [125,128,131,133,134] 134 = true := by
  decide +kernel

theorem centralLateAPSpan02 : CentralLateAPSpan 122 134 false :=
  @centralLateAPSpan_sound 122 134 [125,128,131,133,134] false directedChecks

#print axioms centralLateAPSpan02

end UnifiedSievePilot
