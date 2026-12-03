import SprintCentralActualOrdinaryLow
import SprintCentralSieve
import SprintCentralSieveSwitchReserve

namespace UnifiedSievePilot

open MeasureTheory Finset Real
open scoped Classical

noncomputable section

/-- The signed AP error in the actual unmarked root column. -/
def centralOrdinaryRootAPError (N : ℕ) (bases : Finset ℕ) : ℝ :=
  ordinaryRosserAPError N 1 bases (ordinaryPrimePrefix ⌊exp ((3 / 32) * log (N : ℝ))⌋₊)
    .lower (ordinaryUnmarkedLevel (log (N : ℝ)))

/-- The physical ordinary comparison at the manuscript's middle cutoff.
Its inputs isolate the numerical bounds on the actual marked integral,
the actual AP errors, the high square, and the terminal correction. -/
theorem centralActualOrdinary_budget_of_errors {N : ℕ} {bases : Finset ℕ}
    {abelFee rootCost markCost highCost terminalCost : ℝ}
    (even : Even N) (lower : 90 ≤ log (N : ℝ))
    (basesPrime : ∀ prime ∈ bases, prime.Prime)
    (cutoffBound : 25.2 / log (N : ℝ) ≤
      ordinaryPrimeVolumeBefore (exp ((3 / 32) * log (N : ℝ))) / (5 / 16))
    (markedBudget : (∑ mark ∈ ordinaryPrunedLowMarkIndices N,
        centralRosserMarkedNumerator (25.2 / log (N : ℝ)) (centralMarkedLogCoordinate N mark) /
          (2 * ((mark : ℝ) - 1))) ≤
      (∫ mark in Set.Icc (3 / 32 : ℝ) (21 / 80),
        continuousRosserMarkedPayment (25.2 / log (N : ℝ)) mark) + abelFee)
    (root : -(rootCost * sieveScale N) ≤ centralOrdinaryRootAPError N bases)
    (marked : (∑ mark ∈ ordinaryPrunedLowMarkIndices N, centralOrdinaryLowMarkAPError N mark bases) / 2
      ≤ markCost * sieveScale N)
    (high : ordinaryPrunedHighMarkPayment N bases ≤ highCost * sieveScale N)
    (terminal : ordinaryTerminalCost N bases ≤ terminalCost * sieveScale N)
    (totalCost : abelFee + rootCost + markCost + highCost + terminalCost ≤
      0.207559680 + centralDistributionPrice (log (N : ℝ))) :
    (continuousRosserNetPrincipal (25.2 / log (N : ℝ)) - 0.207559680 -
        centralDistributionPrice (log (N : ℝ))) * sieveScale N + sampleOmittedRefund N ≤
      actualOrdinaryScore N := by
  have lengthPositive : 0 < log (N : ℝ) := by linarith only [lower]
  have positive : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at lengthPositive)
  have cutoffPositive : 0 < 25.2 / log (N : ℝ) := div_pos (by norm_num) lengthPositive
  have cutoffAtMostOne : 25.2 / log (N : ℝ) ≤ 1 :=
    (div_le_iff₀ lengthPositive).mpr (by linarith only [lower])
  have aboveHead : (7 : ℝ) < exp ((3 / 32) * log (N : ℝ)) :=
    (by norm_num : (7 : ℝ) < 77).trans (central_cutoff_gt_seventySeven lower)
  have low := centralActualOrdinary_low_net even positive lengthPositive aboveHead
    cutoffPositive cutoffAtMostOne cutoffBound bases markedBudget
  change -(rootCost * sieveScale N) ≤ ordinaryRosserAPError N 1 bases
    (ordinaryPrimePrefix ⌊exp ((3 / 32) * log (N : ℝ))⌋₊) .lower
    (ordinaryUnmarkedLevel (log (N : ℝ))) at root
  have pruned : (continuousRosserNetPrincipal (25.2 / log (N : ℝ)) -
        abelFee - rootCost - markCost - highCost) * sieveScale N + sampleOmittedRefund N ≤
      ordinaryPrunedMangoldtScore N bases := by
    rw [ordinaryPrunedMangoldtScore_eq_low_high_columns lengthPositive bases]
    unfold ordinaryPrunedHighMarkPayment at high
    simp only [sub_mul] at low high ⊢
    linarith only [low, root, marked, high]
  have physical := ordinary_pilot_physical_budget
    ((by norm_num : (46.43 : ℝ) ≤ 90).trans lower) basesPrime pruned terminal
  have normalized := mul_le_mul_of_nonneg_right totalCost (sieveScale_pos positive).le
  simp only [sub_mul, add_mul] at physical normalized ⊢
  linarith only [physical, normalized]

#print axioms centralActualOrdinary_budget_of_errors

end

end UnifiedSievePilot
