import SprintCentralOrdinaryLateEnvelopeGeometry

namespace UnifiedSievePilot

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem directedChecks : centralLateAPSpanChecked true 180 [183,186,189,193,197,201,206] 206 = true := by
  decide +kernel

theorem centralLateAPSpan05 : CentralLateAPSpan 180 206 true :=
  @centralLateAPSpan_sound 180 206 [183,186,189,193,197,201,206] true directedChecks

#print axioms centralLateAPSpan05

end UnifiedSievePilot
