import SprintCentralIntegralCorpusArithmetic
import SprintCentralIntegralCoverageChunked

namespace UnifiedSievePilot.SprintCentralIntegral

/-- The independently checked grid and the six exact endpoint certificates give the
principal bounds needed by the middle range. -/
theorem corpusCentralPrincipalEndpoints (mass : FirstRejectionMass) :
    CentralPrincipalEndpoints (continuousPrincipal mass.untested mass.tested) :=
  corpus_principal_endpoints mass checkedCorpusChunked

#print axioms corpusCentralPrincipalEndpoints

end UnifiedSievePilot.SprintCentralIntegral
