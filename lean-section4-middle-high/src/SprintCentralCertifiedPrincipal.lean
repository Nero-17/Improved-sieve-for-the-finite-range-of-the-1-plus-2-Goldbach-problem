import SprintCentralActualPrincipal
import SprintCentralIntegralCorpusEndpoints
import SprintCentralSieveMonotonicity

namespace UnifiedSievePilot

open Real SprintCentralIntegral

/-- The certified principal at the six published cutoffs uses the actual
first-rejection integrals. -/
theorem centralCertifiedRosserEndpoints :
    CentralPrincipalEndpoints continuousRosserNetPrincipal :=
  centralRosserNetPrincipal_endpoints
    (corpusCentralPrincipalEndpoints actualContinuousRosserMass)

/-- The integral certificates and the two monotonicity inequalities give the
numerical reserve throughout the closed middle interval. -/
theorem centralCertifiedRosserReserve {length : ℝ}
    (lower : 90 ≤ length) (upper : length ≤ 285) :
    0.000317 ≤ continuousRosserNetPrincipal (25.2 / length) -
      centralRequiredPrice length :=
  central_continuous_margin_of_endpoints centralRosserNetPrincipal_monotone
    central_required_price_antitoneOn centralCertifiedRosserEndpoints lower upper

#print axioms centralCertifiedRosserEndpoints
#print axioms centralCertifiedRosserReserve

end UnifiedSievePilot
