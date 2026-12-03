import SprintCentralOrdinaryLateEnvelopeGeometry

namespace UnifiedSievePilot

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem directedChecks : centralLateAPSpanChecked false 108 [109,111,113,116,119,122] 122 = true := by
  decide +kernel

theorem centralLateAPSpan01 : CentralLateAPSpan 108 122 false :=
  @centralLateAPSpan_sound 108 122 [109,111,113,116,119,122] false directedChecks

#print axioms centralLateAPSpan01

end UnifiedSievePilot
