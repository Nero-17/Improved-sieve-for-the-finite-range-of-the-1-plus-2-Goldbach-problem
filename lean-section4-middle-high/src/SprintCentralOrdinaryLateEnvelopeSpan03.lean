import SprintCentralOrdinaryLateEnvelopeGeometry

namespace UnifiedSievePilot

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem directedChecks : centralLateAPSpanChecked true 134 [139,144,149,153,157,161] 161 = true := by
  decide +kernel

theorem centralLateAPSpan03 : CentralLateAPSpan 134 161 true :=
  @centralLateAPSpan_sound 134 161 [139,144,149,153,157,161] true directedChecks

#print axioms centralLateAPSpan03

end UnifiedSievePilot
