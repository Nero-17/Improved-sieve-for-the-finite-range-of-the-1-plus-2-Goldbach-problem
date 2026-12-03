import SprintCentralActualMargin
import SprintCentralOrdinaryStrongAbel

namespace UnifiedSievePilot

open ChenSections Finset MeasureTheory Real
open SprintCentralIntegral

/-- The stronger actual normalizer on the initial middle interval pays
the extra distribution charge before the published comparison. -/
theorem central_actual_margin_initial_of_strong_columns [GeneralizedRiemannHypothesis]
    (endpoints : CentralPrincipalEndpoints continuousRosserNetPrincipal)
    {N : ℕ} {rootCost markCost : ℝ} (even : Even N)
    (lower : 90 ≤ log (N : ℝ)) (upper : log (N : ℝ) ≤ 108)
    (root : -(rootCost * sieveScale N) ≤ centralOrdinaryRootAPError N ordinaryPilotPruningBases)
    (marked : (∑ mark ∈ ordinaryPrunedLowMarkIndices N,
        centralOrdinaryLowMarkAPError N mark ordinaryPilotPruningBases) / 2 ≤ markCost * sieveScale N)
    (selberg : ∀ mark ∈ ordinaryPrunedHighMarkIndices N,
        ordinaryPrunedSievedColumn N mark ordinaryPilotPruningBases ≤
          (2 * exp eulerMascheroniConstant * (3 / 32) /
            (((mark : ℝ) - 1) * (0.485645 - log (mark : ℝ) / log (N : ℝ)))) * sieveScale N)
    (distribution : rootCost + markCost - 0.00205567 ≤ centralDistributionPrice (log (N : ℝ))) :
    (3 / 10000 : ℝ) * sieveScale N < actualOrdinaryScore N - actualSwitchedScore N ∧
      HasRepresentation N := by
  have lengthPositive : 0 < log (N : ℝ) := by linarith only [lower]
  let cutoff : ℝ := 25.2 / log (N : ℝ)
  let markedPrincipal := ∑ mark ∈ ordinaryPrunedLowMarkIndices N,
    centralRosserMarkedNumerator cutoff (centralMarkedLogCoordinate N mark) / (2 * ((mark : ℝ) - 1))
  let continuousMarked := ∫ mark in Set.Icc (3 / 32 : ℝ) (21 / 80),
    continuousRosserMarkedPayment cutoff mark
  let highPrice := (1.78108 * (3 / 32)) * (∑ mark ∈ ordinaryPrunedHighMarkIndices N,
    centralHighMarkKernelAt (0.485645 : ℝ) (log (N : ℝ)) mark)
  let terminalPrice := 0.306 * exp (-(3 / 32) * log (N : ℝ))
  have cutoffPositive : 0 < cutoff := div_pos (by norm_num) lengthPositive
  have cutoffAtMostOne : cutoff ≤ 1 :=
    (div_le_iff₀ lengthPositive).mpr (by linarith only [lower])
  have combined : markedPrincipal + highPrice + terminalPrice ≤ continuousMarked + 0.207559680 - 0.00205567 :=
    centralOrdinaryStrong_marked_restoration lower cutoffPositive cutoffAtMostOne
  have markedBudget : markedPrincipal ≤ continuousMarked + (markedPrincipal - continuousMarked) := by linarith
  have totalCost : markedPrincipal - continuousMarked + rootCost + markCost + highPrice + terminalPrice ≤
      0.207559680 + centralDistributionPrice (log (N : ℝ)) := by linarith only [combined, distribution]
  have high := centralHighMark_at_level_of_columns (by norm_num : (0.4838 : ℝ) ≤ 0.485645)
    ordinaryPilotPruningBases lengthPositive selberg (price := highPrice) le_rfl
  have ordinary := centralActualOrdinary_budget_of_errors (abelFee := markedPrincipal - continuousMarked)
    (highCost := highPrice) (terminalCost := terminalPrice) even lower ordinaryPilotPruningBases_prime
    (sprintCentralVolume_cutoff lower) markedBudget root marked high (sprintCentralTerminalCost_le_GRH lower) totalCost
  have middleUpper : log (N : ℝ) ≤ 285 := upper.trans (by norm_num)
  exact central_actual_margin_of_small_reserve lower middleUpper centralRosserNetPrincipal_monotone endpoints ordinary
    (centralSwitched_actual_le lower middleUpper)

#print axioms central_actual_margin_initial_of_strong_columns

end UnifiedSievePilot
