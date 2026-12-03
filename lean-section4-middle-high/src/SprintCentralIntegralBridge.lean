import SprintCentralIntegralSixRows
import SprintCentralSieve

namespace UnifiedSievePilot.SprintCentralIntegral

/-- The six exact endpoint certificates yield the input to the central comparison on entire intervals. -/
theorem centralPrincipalEndpoints_of_rows (mass : FirstRejectionMass)
    (bounds : ∀ row : Fin 6, (endpointPrincipalLower row : ℝ) / 10 ^ 6 ≤
      continuousPrincipal mass.untested mass.tested (25.2 / endpoint row)) :
    CentralPrincipalEndpoints (continuousPrincipal mass.untested mass.tested) := by
  constructor
  · convert bounds (0 : Fin 6) using 1 <;> norm_num [endpointPrincipalLower, endpoint]
  · convert bounds (1 : Fin 6) using 1 <;> norm_num [endpointPrincipalLower, endpoint]
  · convert bounds (2 : Fin 6) using 1 <;> norm_num [endpointPrincipalLower, endpoint]
  · convert bounds (3 : Fin 6) using 1 <;> norm_num [endpointPrincipalLower, endpoint]
  · convert bounds (4 : Fin 6) using 1 <;> norm_num [endpointPrincipalLower, endpoint]
  · convert bounds (5 : Fin 6) using 1 <;> norm_num [endpointPrincipalLower, endpoint]

#print axioms centralPrincipalEndpoints_of_rows

end UnifiedSievePilot.SprintCentralIntegral
