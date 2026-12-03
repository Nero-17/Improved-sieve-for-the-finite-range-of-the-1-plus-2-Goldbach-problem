import SwitchedBudgetAssembly
import OrdinaryTerminalRestore

namespace UnifiedSievePilot

open Real Finset

noncomputable section

def ordinaryTerminalCost (N : ℕ) (bases : Finset ℕ) : ℝ :=
  (((N.sqrt : ℝ) + 1) * (log (N : ℝ) / 4) +
      6 * ((bases.card : ℝ) * (log (N : ℝ) / 4))) +
    actualOrdinarySquareDeduction N

/-- Pay the true terminal charges after the ordinary root and the marked
columns have been evaluated on the pruned Mangoldt sum. -/
theorem ordinary_pilot_physical_budget {N : ℕ} {bases : Finset ℕ} {main reserve : ℝ}
    (left : 46.43 ≤ log (N : ℝ)) (prime : ∀ p ∈ bases, p.Prime)
    (columns : main * sieveScale N + sampleOmittedRefund N ≤ ordinaryPrunedMangoldtScore N bases)
    (terminal : ordinaryTerminalCost N bases ≤ reserve * sieveScale N) :
    (main - reserve) * sieveScale N + sampleOmittedRefund N ≤ actualOrdinaryScore N := by
  have positive : 0 < log (N : ℝ) := by linarith
  have survives := actualOrdinaryScore_ge_prunedMangoldt positive bases prime
  unfold ordinaryTerminalCost at terminal
  rw [sub_mul]
  linarith only [columns, terminal, survives]

/-- Row assembly uses the actual arithmetic on both sides. Changing prices
or the margin affects only the scalar comparison, with the same sieve sums. -/
theorem sample_representation_of_price_components {N : ℕ} {bases : Finset ℕ}
    {ordinaryPrice terminalPrice switchedPrice : ℝ}
    (left : 46.43 ≤ log (N : ℝ)) (right : log (N : ℝ) ≤ 46.67)
    (prime : ∀ p ∈ bases, p.Prime)
    (ordinary : ordinaryPrice * sieveScale N + sampleOmittedRefund N ≤ ordinaryPrunedMangoldtScore N bases)
    (terminal : ordinaryTerminalCost N bases ≤ terminalPrice * sieveScale N)
    (switchedNonnegative : 0 ≤ switchedPrice) (switchedAtMost : switchedPrice ≤ 2 / 5)
    (switched : switchedCoreScore N ⌊switchedRadius (log (N : ℝ))⌋₊ ≤
      switchedPrice * (((N : ℝ) / 6) * ordinaryHeadVolume N * switchedAllActiveTailVolume N))
    (gap : (3 / 10000 : ℝ) < ordinaryPrice - terminalPrice - (switchedPrice + 1 / (10 : ℝ) ^ 18)) :
    (3 / 10000 : ℝ) * sieveScale N < actualOrdinaryScore N - actualSwitchedScore N ∧
      HasRepresentation N := by
  have positive : 0 < log (N : ℝ) := by linarith
  have numberPositive : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at positive)
  have scalePositive := sieveScale_pos numberPositive
  have fromOrdinary := ordinary_pilot_physical_budget left prime ordinary terminal
  have fromSwitched := switched_pilot_physical_budget left right switchedNonnegative switchedAtMost switched
  have strict := mul_lt_mul_of_pos_right gap scalePositive
  have result : (3 / 10000 : ℝ) * sieveScale N < actualOrdinaryScore N - actualSwitchedScore N := by
    simp only [sub_mul] at strict
    linarith only [strict, fromOrdinary, fromSwitched]
  have positiveMargin := mul_pos (by norm_num : (0 : ℝ) < 3 / 10000) scalePositive
  exact ⟨result, representation_of_actual_scores positive (sub_pos.mp (positiveMargin.trans result))⟩

#print axioms sample_representation_of_price_components

end

end UnifiedSievePilot
