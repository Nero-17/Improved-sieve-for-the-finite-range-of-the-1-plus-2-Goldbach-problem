import SprintCentralIntegralBridge
import SprintCentralIntegralCorpus
import SprintCentralIntegralProbe105
import SprintCentralIntegralProbe120
import SprintCentralIntegralProbe140
import SprintCentralIntegralProbe165
import SprintCentralIntegralProbe200
import SprintCentralIntegralProbe285

namespace UnifiedSievePilot.SprintCentralIntegral

private def endpointData (row : Fin 6) : NaturalBounds :=
  ![SprintCentralIntegralData405.bounds, SprintCentralIntegralData481.bounds,
    SprintCentralIntegralData583.bounds, SprintCentralIntegralData710.bounds,
    SprintCentralIntegralData887.bounds, SprintCentralIntegralData1319.bounds] row

private theorem corpusDataAt_endpoint (row : Fin 6) :
    corpusDataAt (endpointHeight row) = endpointData row := by
  fin_cases row <;> rfl

theorem corpus_root_arithmetic (row : Fin 6) :
    corpus.untested (endpointHeight row) (endpointRootCapacity row) ≤ endpointRootBound row := by
  change (corpusDataAt (endpointHeight row)).untested (endpointHeight row) (endpointRootCapacity row) ≤
    endpointRootBound row
  rw [corpusDataAt_endpoint]
  fin_cases row
  · exact rootArithmetic105
  · exact rootArithmetic120
  · exact rootArithmetic140
  · exact rootArithmetic165
  · exact rootArithmetic200
  · exact rootArithmetic285

theorem corpus_exterior_arithmetic (row : Fin 6) :
    endpointExteriorTicks corpus row ≤ endpointExteriorBound row := by
  have same : endpointExteriorTicks corpus row = endpointExteriorTicks (endpointData row) row := by
    simp only [endpointExteriorTicks, corpus, rowsByHeight, corpusDataAt_endpoint]
  rw [same]
  fin_cases row
  · exact exteriorArithmetic105
  · exact exteriorArithmetic120
  · exact exteriorArithmetic140
  · exact exteriorArithmetic165
  · exact exteriorArithmetic200
  · exact exteriorArithmetic285

/-- Exact central comparison inputs assembled from the checked table and the same endpoint shards. -/
theorem corpus_principal_endpoints (mass : FirstRejectionMass)
    (checked : ∀ height, 128 < height → height ≤ 1448 →
      ∀ capacity, capacity ≤ 7335 → gridCellChecked 128 (10 ^ 12) corpus height capacity = true) :
    CentralPrincipalEndpoints (continuousPrincipal mass.untested mass.tested) :=
  centralPrincipalEndpoints_of_rows mass (fun row =>
    continuousPrincipal_endpoints_of_checkedTables mass corpus checked row
      (corpus_root_arithmetic row) (corpus_exterior_arithmetic row))

#print axioms corpus_principal_endpoints

end UnifiedSievePilot.SprintCentralIntegral
