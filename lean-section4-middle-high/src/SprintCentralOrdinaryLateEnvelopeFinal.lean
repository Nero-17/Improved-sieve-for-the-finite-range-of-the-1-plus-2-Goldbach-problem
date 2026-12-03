import SprintCentralOrdinaryLateEnvelopeSpan01
import SprintCentralOrdinaryLateEnvelopeSpan02
import SprintCentralOrdinaryLateEnvelopeSpan03
import SprintCentralOrdinaryLateEnvelopeSpan04
import SprintCentralOrdinaryLateEnvelopeSpan05
import SprintCentralOrdinaryLateEnvelopeSpan06

namespace UnifiedSievePilot

/-- The exact directed five-term AP envelope is bounded over every real
height from 108 through 285. -/
theorem centralOrdinaryLateAPEnvelope_le {length : ℝ} (lower : 108 ≤ length)
    (upper : length ≤ 285) : centralOrdinaryLateAPEnvelope length ≤ 1.157 := by
  have before : CentralLateAPSpan 108 134 false :=
    @centralLateAPSpan_join 108 122 134 false centralLateAPSpan01 centralLateAPSpan02
  have first : CentralLateAPSpan 134 180 true :=
    @centralLateAPSpan_join 134 161 180 true centralLateAPSpan03 centralLateAPSpan04
  have last : CentralLateAPSpan 180 285 true :=
    @centralLateAPSpan_join 180 206 285 true centralLateAPSpan05 centralLateAPSpan06
  have after : CentralLateAPSpan 134 285 true :=
    @centralLateAPSpan_join 134 180 285 true first last
  exact centralLateAPEnvelope_of_spans before after lower upper

#print axioms centralOrdinaryLateAPEnvelope_le

end UnifiedSievePilot
