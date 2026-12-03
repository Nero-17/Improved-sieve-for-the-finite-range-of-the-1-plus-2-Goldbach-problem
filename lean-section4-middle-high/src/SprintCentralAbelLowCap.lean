import SprintCentralAbelLowActualPrice
import SprintCentralAbelRightCap

namespace UnifiedSievePilot

open ChenSections Finset MeasureTheory Real Set
open SprintCentralIntegral

noncomputable section

/-- The actual low marked principal has the priced continuous bound used
by the central actual ordinary budget. -/
theorem centralLowMark_weightedReciprocals [GeneralizedRiemannHypothesis] {N : ℕ} {cutoff : ℝ}
    (lower : 90 ≤ log (N : ℝ)) (cutoffPositive : 0 < cutoff) (cutoffAtMostOne : cutoff ≤ 1) :
    (∑ prime ∈ ordinaryPrunedLowMarkIndices N,
      centralRosserMarkedNumerator cutoff (centralMarkedLogCoordinate N prime) /
        (2 * ((prime : ℝ) - 1))) ≤
    (∫ mark in Set.Icc (3 / 32 : ℝ) (21 / 80), continuousRosserMarkedPayment cutoff mark) +
      (2 * 1.78108 * (3 / 32) / (0.475 - 21 / 80)) * centralAbelLowFee (log (N : ℝ)) := by
  let fee := centralAbelLowFee (log (N : ℝ))
  have feeNonnegative : 0 ≤ fee := centralAbelLowFee_nonneg lower
  obtain ⟨openSuffix, closedSuffix⟩ := centralMarkedPrimeMeasure_low_suffixes lower
  have total : (centralMarkedPrimeMeasure N).real (Set.Ioc (3 / 32 : ℝ) (21 / 80)) -
      centralMarkedContinuousMeasure.real (Set.Ioc (3 / 32 : ℝ) (21 / 80)) ≤ fee := by
    have bound := openSuffix (3 / 32) ⟨le_rfl, by norm_num⟩
    exact sub_le_iff_le_add'.mpr bound
  have low := centralRosserMarkedPrimeSum_le_integral (by linarith only [lower]) cutoffPositive
    cutoffAtMostOne feeNonnegative total openSuffix closedSuffix
  have combined :
      centralRosserMarkedNumerator cutoff (3 / 32) * fee +
        (centralRosserMarkedNumerator cutoff (21 / 80) - centralRosserMarkedNumerator cutoff (3 / 32)) * fee =
        centralRosserMarkedNumerator cutoff (21 / 80) * fee := by ring
  rw [combined] at low
  exact low.trans (add_le_add_right
    (mul_le_mul_of_nonneg_right (centralRosserMarkedNumerator_right_le_paper cutoffPositive) feeNonnegative) _)

#print axioms centralLowMark_weightedReciprocals

end
end UnifiedSievePilot
