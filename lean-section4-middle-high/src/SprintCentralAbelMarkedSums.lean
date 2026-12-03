import SprintCentralAbelCombinedPrice
import SprintCentralAbelHighActual
import SprintCentralAbelLowCap

namespace UnifiedSievePilot

open ChenSections Finset MeasureTheory Real Set
open SprintCentralIntegral

noncomputable section

/-- The actual low Rosser and high Selberg marked-prime principal sums fit
the manuscript's unchanged combined Abel budget. -/
theorem centralMarkedPrincipalSums_le_paper [GeneralizedRiemannHypothesis] {N : ℕ} {cutoff : ℝ}
    (lower : 90 ≤ log (N : ℝ)) (cutoffPositive : 0 < cutoff) (cutoffAtMostOne : cutoff ≤ 1) :
    (∑ prime ∈ ordinaryPrunedLowMarkIndices N,
        centralRosserMarkedNumerator cutoff (centralMarkedLogCoordinate N prime) /
          (2 * ((prime : ℝ) - 1))) +
      (1.78108 * (3 / 32)) * (∑ prime ∈ ordinaryPrunedHighMarkIndices N,
        sprintTailHighMarkKernel (log (N : ℝ)) prime) ≤
      (∫ mark in Icc (3 / 32 : ℝ) (21 / 80), continuousRosserMarkedPayment cutoff mark) +
        sprintTailHighMarkPrincipal + sprintTailOrdinaryAbel (log (N : ℝ)) := by
  have low := centralLowMark_weightedReciprocals lower cutoffPositive cutoffAtMostOne
  have high := centralHighMark_weightedReciprocals lower
  have priced := centralAbelLowHigh_le_paper lower
  linarith only [low, high, priced]

#print axioms centralMarkedPrincipalSums_le_paper

end
end UnifiedSievePilot
