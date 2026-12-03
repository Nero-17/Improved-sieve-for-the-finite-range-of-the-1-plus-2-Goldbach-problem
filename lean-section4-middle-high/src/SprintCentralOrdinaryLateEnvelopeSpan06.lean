import SprintCentralOrdinaryLateEnvelopeGeometry

namespace UnifiedSievePilot

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem directedChecks : centralLateAPSpanChecked true 206 [212,219,228,239,255,278,285] 285 = true := by
  decide +kernel

theorem centralLateAPSpan06 : CentralLateAPSpan 206 285 true :=
  @centralLateAPSpan_sound 206 285 [212,219,228,239,255,278,285] true directedChecks

#print axioms centralLateAPSpan06

end UnifiedSievePilot
