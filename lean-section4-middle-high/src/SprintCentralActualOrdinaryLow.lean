import SprintCentralActualOrdinaryColumns
import OrdinaryPrunedRefund

namespace UnifiedSievePilot

open MeasureTheory Finset Real
open scoped Classical

noncomputable section

/-- Absolute AP error for one actual ordinary low mark. -/
def centralOrdinaryLowMarkAPError (N mark : ℕ) (bases : Finset ℕ) : ℝ :=
  |ordinaryRosserAPError N mark bases
    (ordinaryPrimePrefix ⌊exp ((3 / 32) * log (N : ℝ))⌋₊) .upper
    (ordinaryMarkedLevel (log (N : ℝ)) mark)|

/-- The actual low marked charge and the shared refund fit in the full
reciprocal weighted principal plus the actual marked AP error. -/
theorem centralActualOrdinary_low_charge {N : ℕ} {cutoff : ℝ} (even : Even N)
    (positive : 0 < N) (lengthPositive : 0 < log (N : ℝ))
    (aboveHead : (7 : ℝ) < exp ((3 / 32) * log (N : ℝ)))
    (cutoffPositive : 0 < cutoff) (cutoffAtMostOne : cutoff ≤ 1)
    (cutoffBound : cutoff ≤ ordinaryPrimeVolumeBefore (exp ((3 / 32) * log (N : ℝ))) / (5 / 16))
    (bases : Finset ℕ) :
    (∑ mark ∈ ordinaryPrunedLowMarkIndices N, ordinaryPrunedSievedColumn N mark bases) / 2 +
        sampleOmittedRefund N ≤
      (∑ mark ∈ ordinaryPrunedLowMarkIndices N,
        centralRosserMarkedNumerator cutoff (centralMarkedLogCoordinate N mark) /
          (2 * ((mark : ℝ) - 1))) * sieveScale N +
        (∑ mark ∈ ordinaryPrunedLowMarkIndices N, centralOrdinaryLowMarkAPError N mark bases) / 2 := by
  let principal (mark : ℕ) :=
    centralRosserMarkedNumerator cutoff (centralMarkedLogCoordinate N mark) / ((mark : ℝ) - 1)
  let price (mark : ℕ) :=
    principal mark + centralOrdinaryLowMarkAPError N mark bases / sieveScale N
  have scalePositive := sieveScale_pos positive
  have priceScaled (mark : ℕ) :
      price mark * sieveScale N =
        principal mark * sieveScale N + centralOrdinaryLowMarkAPError N mark bases := by
    dsimp only [price]
    rw [add_mul, div_mul_cancel₀ _ scalePositive.ne']
  have columns (mark : ℕ) (member : mark ∈ ordinaryPrunedLowMarkIndices N)
      (_ : mark ∉ omittedSwitchedPrimes N (switchedRadius (log (N : ℝ)))) :
      ordinaryPrunedSievedColumn N mark bases ≤ price mark * sieveScale N := by
    rw [priceScaled]
    exact centralActualOrdinary_mark_column even positive lengthPositive aboveHead
      cutoffPositive cutoffAtMostOne cutoffBound member bases
  have refundPrice (mark : ℕ)
      (member : mark ∈ omittedSwitchedPrimes N (switchedRadius (log (N : ℝ)))) :
      1 / ((mark : ℝ) - 1) ≤ price mark := by
    have lowMember := omittedSwitchedPrimes_subset_ordinaryLow lengthPositive member
    have prime := (pilotPrunedLowMark_support lowMember).1
    have denominatorPositive : 0 < (mark : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast prime.one_lt)
    exact (div_le_div_of_nonneg_right (centralRosserMarkedNumerator_atLeastOne cutoff _)
      denominatorPositive.le).trans
        (le_add_of_nonneg_right (div_nonneg (abs_nonneg _) scalePositive.le))
  have charge := ordinaryLowMarkCharge_add_refund_le lengthPositive bases price columns
    (sampleOmittedRefund_le_of_principal_columns lengthPositive price refundPrice)
  have halfSum : (∑ mark ∈ ordinaryPrunedLowMarkIndices N, principal mark) / 2 =
      ∑ mark ∈ ordinaryPrunedLowMarkIndices N,
        centralRosserMarkedNumerator cutoff (centralMarkedLogCoordinate N mark) /
          (2 * ((mark : ℝ) - 1)) := by
    rw [Finset.sum_div]
    apply sum_congr rfl
    intro mark _
    unfold principal
    rw [div_div, mul_comm ((mark : ℝ) - 1) 2]
  refine charge.trans_eq ?_
  simp_rw [priceScaled, sum_add_distrib, ← sum_mul]
  rw [← halfSum]
  ring

/-- The compensated physical low net follows from the root and each actual
column once the marked integral has been priced. The AP terms remain
explicit and can be bounded by the manuscript's distribution argument. -/
theorem centralActualOrdinary_low_net {N : ℕ} {cutoff abelFee : ℝ} (even : Even N)
    (positive : 0 < N) (lengthPositive : 0 < log (N : ℝ))
    (aboveHead : (7 : ℝ) < exp ((3 / 32) * log (N : ℝ)))
    (cutoffPositive : 0 < cutoff) (cutoffAtMostOne : cutoff ≤ 1)
    (cutoffBound : cutoff ≤ ordinaryPrimeVolumeBefore (exp ((3 / 32) * log (N : ℝ))) / (5 / 16))
    (bases : Finset ℕ)
    (markedBudget : (∑ mark ∈ ordinaryPrunedLowMarkIndices N,
        centralRosserMarkedNumerator cutoff (centralMarkedLogCoordinate N mark) /
          (2 * ((mark : ℝ) - 1))) ≤
      (∫ mark in Set.Icc (3 / 32 : ℝ) (21 / 80), continuousRosserMarkedPayment cutoff mark) + abelFee) :
    (continuousRosserNetPrincipal cutoff - abelFee) * sieveScale N +
        ordinaryRosserAPError N 1 bases (ordinaryPrimePrefix ⌊exp ((3 / 32) * log (N : ℝ))⌋₊)
          .lower (ordinaryUnmarkedLevel (log (N : ℝ))) -
        (∑ mark ∈ ordinaryPrunedLowMarkIndices N, centralOrdinaryLowMarkAPError N mark bases) / 2 +
        sampleOmittedRefund N ≤
      ordinaryPrunedSievedColumn N 1 bases -
        (∑ mark ∈ ordinaryPrunedLowMarkIndices N, ordinaryPrunedSievedColumn N mark bases) / 2 := by
  have root := centralActualOrdinary_root_column even positive lengthPositive aboveHead
    cutoffPositive cutoffAtMostOne cutoffBound bases
  have low := centralActualOrdinary_low_charge even positive lengthPositive aboveHead
    cutoffPositive cutoffAtMostOne cutoffBound bases
  have marked := mul_le_mul_of_nonneg_right markedBudget (sieveScale_pos positive).le
  unfold continuousRosserNetPrincipal
  simp only [sub_mul, add_mul] at root marked ⊢
  linarith only [root, low, marked]

#print axioms centralActualOrdinary_low_charge
#print axioms centralActualOrdinary_low_net

end

end UnifiedSievePilot
