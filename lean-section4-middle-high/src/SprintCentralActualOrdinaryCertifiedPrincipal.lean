import SprintCentralActualOrdinaryBudget
import SprintCentralAbelMarkedSums
import SprintCentralVolumeCertified
import SprintTailBaseHighProjection

namespace UnifiedSievePilot

open ChenSections Finset MeasureTheory Real
open SprintCentralIntegral

/-- The ordinary comparison with the certified volume and the joint Abel
budget for the actual low and high marked-prime principal sums. -/
theorem centralActualOrdinary_of_certified_principal [GeneralizedRiemannHypothesis]
    {N : ℕ} {bases : Finset ℕ} {rootCost markCost terminalCost : ℝ}
    (even : Even N) (lower : 90 ≤ log (N : ℝ))
    (basesPrime : ∀ prime ∈ bases, prime.Prime)
    (root : -(rootCost * sieveScale N) ≤ centralOrdinaryRootAPError N bases)
    (marked : (∑ mark ∈ ordinaryPrunedLowMarkIndices N,
        centralOrdinaryLowMarkAPError N mark bases) / 2 ≤ markCost * sieveScale N)
    (selberg : ∀ mark ∈ ordinaryPrunedHighMarkIndices N,
        ordinaryPrunedSievedColumn N mark bases ≤
          (2 * exp eulerMascheroniConstant * (3 / 32) /
            (((mark : ℝ) - 1) * (0.4838 - log (mark : ℝ) / log (N : ℝ)))) * sieveScale N)
    (terminal : ordinaryTerminalCost N bases ≤ terminalCost * sieveScale N)
    (distribution : rootCost + markCost + terminalCost + sprintTailOrdinaryAbel (log (N : ℝ)) ≤
      0.000475762805 + centralDistributionPrice (log (N : ℝ))) :
    (continuousRosserNetPrincipal (25.2 / log (N : ℝ)) - 0.207559680 -
      centralDistributionPrice (log (N : ℝ))) * sieveScale N + sampleOmittedRefund N ≤
    actualOrdinaryScore N := by
  have lengthPositive : 0 < log (N : ℝ) := by linarith only [lower]
  let cutoff : ℝ := 25.2 / log (N : ℝ)
  let markedPrincipal := ∑ mark ∈ ordinaryPrunedLowMarkIndices N,
    centralRosserMarkedNumerator cutoff (centralMarkedLogCoordinate N mark) / (2 * ((mark : ℝ) - 1))
  let continuousMarked := ∫ mark in Set.Icc (3 / 32 : ℝ) (21 / 80),
    continuousRosserMarkedPayment cutoff mark
  let highPrice := (1.78108 * (3 / 32)) * (∑ mark ∈ ordinaryPrunedHighMarkIndices N,
    sprintTailHighMarkKernel (log (N : ℝ)) mark)
  have cutoffPositive : 0 < cutoff := div_pos (by norm_num) lengthPositive
  have cutoffAtMostOne : cutoff ≤ 1 :=
    (div_le_iff₀ lengthPositive).mpr (by linarith only [lower])
  have combined : markedPrincipal + highPrice ≤ continuousMarked +
      sprintTailHighMarkPrincipal + sprintTailOrdinaryAbel (log (N : ℝ)) :=
    centralMarkedPrincipalSums_le_paper lower cutoffPositive cutoffAtMostOne
  have markedBudget : markedPrincipal ≤ continuousMarked + (markedPrincipal - continuousMarked) := by
    linarith
  have totalCost : markedPrincipal - continuousMarked + rootCost + markCost + highPrice + terminalCost ≤
      0.207559680 + centralDistributionPrice (log (N : ℝ)) := by
    linarith only [combined, distribution, sprintTailHighMarkPrincipal_le]
  exact centralActualOrdinary_budget_of_errors (abelFee := markedPrincipal - continuousMarked)
    (highCost := highPrice) even lower basesPrime (sprintCentralVolume_cutoff lower) markedBudget root marked
    (sprintHighMark_of_columns bases lengthPositive selberg le_rfl) terminal totalCost

#print axioms centralActualOrdinary_of_certified_principal

end UnifiedSievePilot
