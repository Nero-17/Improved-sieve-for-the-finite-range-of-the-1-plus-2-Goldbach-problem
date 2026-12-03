import SprintCentralActualPrincipal
import SprintCentralOrdinaryRestorationPrice
import SprintCentralSwitchedClosed
import SprintCentralTerminalCost

namespace UnifiedSievePilot

open ChenSections Finset Real

/-- Middle-range assembly using the complete actual switched and terminal
proofs. The endpoint certificate and ordinary distribution inputs remain explicit. -/
theorem central_actual_margin_of_ordinary_distribution [GeneralizedRiemannHypothesis]
    (endpoints : CentralPrincipalEndpoints continuousRosserNetPrincipal)
    {N : ℕ} {rootCost markCost : ℝ} (even : Even N)
    (lower : 90 ≤ log (N : ℝ)) (upper : log (N : ℝ) ≤ 285)
    (root : -(rootCost * sieveScale N) ≤ centralOrdinaryRootAPError N ordinaryPilotPruningBases)
    (marked : (∑ mark ∈ ordinaryPrunedLowMarkIndices N,
        centralOrdinaryLowMarkAPError N mark ordinaryPilotPruningBases) / 2 ≤ markCost * sieveScale N)
    (selberg : ∀ mark ∈ ordinaryPrunedHighMarkIndices N,
        ordinaryPrunedSievedColumn N mark ordinaryPilotPruningBases ≤
          (2 * exp eulerMascheroniConstant * (3 / 32) /
            (((mark : ℝ) - 1) * (0.4838 - log (mark : ℝ) / log (N : ℝ)))) * sieveScale N)
    (distribution : rootCost + markCost ≤ centralDistributionPrice (log (N : ℝ))) :
    (3 / 10000 : ℝ) * sieveScale N < actualOrdinaryScore N - actualSwitchedScore N ∧
      HasRepresentation N := by
  have ordinary := centralActualOrdinary_of_AP_budget even lower ordinaryPilotPruningBases_prime
    root marked selberg (sprintCentralTerminalCost_le_GRH lower) distribution
  exact central_actual_margin_of_small_reserve lower upper centralRosserNetPrincipal_monotone endpoints
    ordinary (centralSwitched_actual_le lower upper)

#print axioms central_actual_margin_of_ordinary_distribution

end UnifiedSievePilot
