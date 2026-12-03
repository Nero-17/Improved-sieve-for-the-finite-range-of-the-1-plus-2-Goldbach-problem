import OrdinaryTerminalArithmetic
import OrdinaryTerminalReciprocal
import OrdinaryTerminalRestore

namespace UnifiedSievePilot

open Finset Real
open scoped Classical

noncomputable section

def ordinarySmallSquareIndices (N : ℕ) : Finset ℕ :=
  (actualSquareIndices N).filter (fun q => (q : ℝ) ≤ exp (log (N : ℝ) / 5))

def ordinaryLargeSquareIndices (N : ℕ) : Finset ℕ :=
  (actualSquareIndices N).filter (fun q => ¬(q : ℝ) ≤ exp (log (N : ℝ) / 5))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
/-- A bound for the actual square deduction from the genuine four-head
columns and actual sampled large-prime progressions. -/
theorem actualOrdinarySquareDeduction_le_pilot {N : ℕ}
    (left : (4643 / 100 : ℝ) ≤ log (N : ℝ)) (right : log (N : ℝ) ≤ 4667 / 100)
    (smallError : ℕ → ℝ)
    (smallColumns : ∀ q ∈ ordinarySmallSquareIndices N,
      actualSquareProgression N q ≤
        ((N : ℝ) / 6) * terminalSquareHeadVolume N * (1 / ((q : ℝ) * ((q : ℝ) - 1))) +
          smallError q)
    (errorBudget :
      (∑ q ∈ ordinarySmallSquareIndices N, smallError q) / 2 ≤
        ((N : ℝ) / 6) * (12 * exp (-(3 / 10) * log (N : ℝ))))
    (sampledTail :
      (∑ q ∈ ordinaryLargeSquareIndices N,
        centralOrdinaryComplementSquare (log (N : ℝ)) q * actualSquareProgression N q) ≤
        ((N : ℝ) / 6) * (0.22 * exp (-(1 / 5) * log (N : ℝ)))) :
    actualOrdinarySquareDeduction N ≤ sieveScale N * ordinaryTerminalSquareBudget (log (N : ℝ)) := by
  have lengthNonnegative : 0 ≤ log (N : ℝ) := by linarith only [left]
  have physicalCutoff := (ordinaryPilot_primeCutoff left right).1
  have prime (q : ℕ) (member : q ∈ ordinarySmallSquareIndices N) : q.Prime :=
    (mem_filter.mp (mem_filter.mp member).1).2.1
  have after (q : ℕ) (member : q ∈ ordinarySmallSquareIndices N) : 77 < q := by
    have above := (mem_filter.mp (mem_filter.mp member).1).2.2
    exact_mod_cast physicalCutoff.trans_lt above
  have main := terminalPrimeSquareReciprocal_le (ordinarySmallSquareIndices N) prime after
  have headPositive : 0 ≤ ((N : ℝ) / 6) * terminalSquareHeadVolume N := by
    apply mul_nonneg (by positivity)
    unfold terminalSquareHeadVolume
    apply prod_nonneg
    intro q member
    have lower : (2 : ℝ) < q := by
      exact_mod_cast (mem_filter.mp (mem_filter.mp member).1).2.2.1
    change 0 ≤ 1 - 1 / ((q : ℝ) - 1)
    exact sub_nonneg.mpr ((div_le_one (by linarith)).mpr (by linarith))
  have markWeight (q : ℕ) (member : q ∈ ordinarySmallSquareIndices N) :
      centralOrdinaryComplementSquare (log (N : ℝ)) q = 1 / 2 := by
    have below : (q : ℝ) ≤ exp (log (N : ℝ) / 5) := (mem_filter.mp member).2
    have sampled := below.trans (exp_le_exp.mpr (by linarith only [lengthNonnegative] :
      log (N : ℝ) / 5 ≤ (31 / 96) * log (N : ℝ)))
    exact ite_eq_left sampled
  have smallSum :
      (∑ q ∈ ordinarySmallSquareIndices N,
        centralOrdinaryComplementSquare (log (N : ℝ)) q * actualSquareProgression N q) ≤
      (((N : ℝ) / 6) * terminalSquareHeadVolume N * 0.00243 +
        ∑ q ∈ ordinarySmallSquareIndices N, smallError q) / 2 := by
    have bound := sum_le_sum smallColumns
    rw [sum_add_distrib, ← mul_sum] at bound
    have numeric := mul_le_mul_of_nonneg_left main headPositive
    calc
      _ = (∑ q ∈ ordinarySmallSquareIndices N, actualSquareProgression N q) / 2 := by
        simp_rw [mul_comm (centralOrdinaryComplementSquare _ _)]
        rw [sum_div]
        exact sum_congr rfl fun q member => by rw [markWeight q member]; ring
      _ ≤ _ := by
        have numerator := bound.trans (add_le_add numeric
          (le_rfl : (∑ q ∈ ordinarySmallSquareIndices N, smallError q) ≤ _))
        exact div_le_div_of_nonneg_right numerator (by norm_num : (0 : ℝ) ≤ 2)
  have split := sum_filter_add_sum_filter_not (actualSquareIndices N)
    (fun q : ℕ => (q : ℝ) ≤ exp (log (N : ℝ) / 5))
    (fun q => centralOrdinaryComplementSquare (log (N : ℝ)) q * actualSquareProgression N q)
  change (∑ q ∈ ordinarySmallSquareIndices N, centralOrdinaryComplementSquare (log (N : ℝ)) q *
      actualSquareProgression N q) +
    (∑ q ∈ ordinaryLargeSquareIndices N, centralOrdinaryComplementSquare (log (N : ℝ)) q *
      actualSquareProgression N q) = _ at split
  rw [actualOrdinarySquareDeduction_eq_progressions, ← split]
  have normalization := ordinaryPilot_volume_lower left right
  have absoluteCoefficient : 0 ≤
      (12 * exp (-(3 / 10) * log (N : ℝ)) + 0.22 * exp (-(1 / 5) * log (N : ℝ))) / 0.16468 := by
    positivity
  have absolutePaid := mul_le_mul_of_nonneg_right normalization absoluteCoefficient
  have headPaid := mul_le_mul_of_nonneg_right (ordinaryPilot_squareHeadScale_le left right)
    (show (0 : ℝ) ≤ 0.00243 / 2 by norm_num)
  calc
    _ ≤ (((N : ℝ) / 6) * terminalSquareHeadVolume N * (0.00243 / 2) +
        ((N : ℝ) / 6) * (12 * exp (-(3 / 10) * log (N : ℝ)) +
          0.22 * exp (-(1 / 5) * log (N : ℝ)))) := by
      linarith only [smallSum, errorBudget, sampledTail]
    _ ≤ _ := by
      unfold ordinaryTerminalSquareBudget
      calc
        _ = _ := by
          show _ = (((N : ℝ) / 6) * terminalSquareHeadVolume N) * (0.00243 / 2) +
            (((N : ℝ) / 6) * 0.16468) *
              ((12 * exp (-(3 / 10) * log (N : ℝ)) + 0.22 * exp (-(1 / 5) * log (N : ℝ))) / 0.16468)
          ring
        _ ≤ _ := (add_le_add headPaid absolutePaid).trans_eq (by ring)

/-- The cheaper exact restoration applies when the analytic lower bound is
already for the ordinary pruned score. This path pays the actual square
deduction and restores only terms actually removed from that score. -/
theorem actualOrdinaryScore_ge_pilotTerminal {N : ℕ}
    (left : (4643 / 100 : ℝ) ≤ log (N : ℝ)) (right : log (N : ℝ) ≤ 4667 / 100)
    (bases : Finset ℕ) (prime : ∀ p ∈ bases, p.Prime)
    (restore : ((((N.sqrt : ℝ) + 1) * (log (N : ℝ) / 4)) +
        6 * ((bases.card : ℝ) * (log (N : ℝ) / 4))) ≤
      sieveScale N * ordinaryTerminalRestorationBudget (log (N : ℝ)))
    (squares : actualOrdinarySquareDeduction N ≤
      sieveScale N * ordinaryTerminalSquareBudget (log (N : ℝ))) :
    ordinaryPrunedMangoldtScore N bases - 0.004156 * sieveScale N ≤ actualOrdinaryScore N := by
  have lengthPositive : 0 < log (N : ℝ) := by linarith only [left]
  have positive : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at lengthPositive)
  have arithmetic := (ordinaryTerminalBudgets_le (length := log (N : ℝ))
    (by linarith only [left]) (by linarith only [right])).2.2
  have price := mul_le_mul_of_nonneg_left arithmetic (sieveScale_pos positive).le
  rw [mul_add] at price
  have physical := actualOrdinaryScore_ge_prunedMangoldt lengthPositive bases prime
  linarith only [physical, restore, squares, price]

#print axioms actualOrdinarySquareDeduction_le_pilot
#print axioms actualOrdinaryScore_ge_pilotTerminal

end
end UnifiedSievePilot
