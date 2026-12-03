import SprintCentralAbelPrimeMeasure
import SprintCentralMarkedAbelWeight
import SprintRosserActualPrincipal

namespace UnifiedSievePilot

open MeasureTheory Real Set Finset
open SprintCentralIntegral
open scoped Classical

noncomputable section

/-- The actual continuous marked upper coefficient before the reciprocal
prime weight or the measure `dx/(2*x)` is applied. -/
def centralRosserMarkedNumerator (cutoff mark : ℝ) : ℝ :=
  1 + (continuousFirstRejectionMass true ((19 / 40 - mark) / (3 / 32)) cutoff 1).toReal

theorem centralRosserMarkedNumerator_eq (cutoff mark : ℝ) (positive : 0 < cutoff) :
    centralRosserMarkedNumerator cutoff mark =
      1 + actualContinuousRosserMass.tested (markedCapacity cutoff mark) (1 / cutoff) / cutoff := by
  have capacity : ((19 / 40 - mark) / (3 / 32)) / cutoff = markedCapacity cutoff mark := by
    unfold markedCapacity
    rw [div_div]
  unfold centralRosserMarkedNumerator
  rw [continuousFirstRejectionMass_toReal_eq_scaled true _ positive, capacity]
  rfl

theorem centralRosserMarkedNumerator_atLeastOne (cutoff mark : ℝ) :
    1 ≤ centralRosserMarkedNumerator cutoff mark :=
  le_add_of_nonneg_right ENNReal.toReal_nonneg

theorem centralRosserMarkedNumerator_monotone {cutoff : ℝ}
    (positive : 0 < cutoff) (atMostOne : cutoff ≤ 1) :
    Monotone (centralRosserMarkedNumerator cutoff) := by
  have identity : centralRosserMarkedNumerator cutoff = fun mark =>
      1 + actualContinuousRosserMass.tested (markedCapacity cutoff mark) (1 / cutoff) / cutoff :=
    funext fun mark => centralRosserMarkedNumerator_eq cutoff mark positive
  rw [identity]
  exact markedAbelWeight_monotone actualContinuousRosserMass positive atMostOne

/-- The true reciprocal-prime weighted sum of the Rosser upper coefficient
is bounded by the paper's marked integral plus the specified Abel errors. -/
theorem centralRosserMarkedPrimeSum_le_integral {N : ℕ} {cutoff totalError suffixError : ℝ}
    (lengthPositive : 0 < log (N : ℝ)) (positive : 0 < cutoff) (atMostOne : cutoff ≤ 1)
    (suffixNonnegative : 0 ≤ suffixError)
    (total : (centralMarkedPrimeMeasure N).real (Ioc (3 / 32 : ℝ) (21 / 80)) -
      centralMarkedContinuousMeasure.real (Ioc (3 / 32 : ℝ) (21 / 80)) ≤ totalError)
    (openSuffix : ∀ start ∈ Icc (3 / 32 : ℝ) (21 / 80),
      (centralMarkedPrimeMeasure N).real (Ioc start (21 / 80)) ≤
        centralMarkedContinuousMeasure.real (Ioc start (21 / 80)) + suffixError)
    (closedSuffix : ∀ start ∈ Ioc (3 / 32 : ℝ) (21 / 80),
      (centralMarkedPrimeMeasure N).real (Icc start (21 / 80)) ≤
        centralMarkedContinuousMeasure.real (Icc start (21 / 80)) + suffixError) :
    (∑ prime ∈ ordinaryPrunedLowMarkIndices N,
        centralRosserMarkedNumerator cutoff (centralMarkedLogCoordinate N prime) /
          (2 * ((prime : ℝ) - 1))) ≤
      (∫ mark in Icc (3 / 32 : ℝ) (21 / 80), continuousRosserMarkedPayment cutoff mark) +
        (centralRosserMarkedNumerator cutoff (3 / 32) * totalError +
          (centralRosserMarkedNumerator cutoff (21 / 80) -
            centralRosserMarkedNumerator cutoff (3 / 32)) * suffixError) := by
  have increasing := centralRosserMarkedNumerator_monotone positive atMostOne
  have comparison := centralMarkedPrimeMeasure_weighted_upper lengthPositive
    increasing.measurable (increasing.monotoneOn (Icc (3 / 32 : ℝ) (21 / 80)))
    (zero_le_one.trans (centralRosserMarkedNumerator_atLeastOne cutoff (3 / 32)))
    suffixNonnegative total openSuffix closedSuffix
  simpa only [centralRosserMarkedNumerator, continuousRosserMarkedPayment,
    integral_Icc_eq_integral_Ioc] using comparison

#print axioms centralRosserMarkedNumerator_monotone
#print axioms centralRosserMarkedPrimeSum_le_integral

end

end UnifiedSievePilot
