import SprintCentralOrdinaryLateEnvelopeGeometry

namespace UnifiedSievePilot

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem directedChecks : centralLateAPSpanChecked true 161 [165,168,171,174,177,180] 180 = true := by
  decide +kernel

theorem centralLateAPSpan04 : CentralLateAPSpan 161 180 true :=
  @centralLateAPSpan_sound 161 180 [165,168,171,174,177,180] true directedChecks

#print axioms centralLateAPSpan04

end UnifiedSievePilot
