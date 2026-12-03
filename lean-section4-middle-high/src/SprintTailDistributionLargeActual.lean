import SprintTailDistributionFiberCounts
import SprintTailDistributionTheta
import SprintTailDistributionHarmonicBox
import SprintTailDistributionAngularCompare
import SprintTailDistributionLastPrimeData
import SprintTailTerminalLargePrimeFiber
import SprintTailTerminalSecondary

namespace UnifiedSievePilot

open Finset Real ChenSections
open scoped Classical BigOperators

noncomputable section

def tailDistributionNonSingletonCount (N last : ℕ) (sample : ℕ → ℝ) : ℝ :=
  (tailDistributionUnmarkedRank N last 1 sample).card +
    ((tailDistributionMarkedRank N last 1 sample).card : ℝ) / 2

theorem tailDistributionAfterHead_cutoffLarge {N : ℕ} (tail : 280 ≤ log (N : ℝ)) :
    14938 ≤ exp ((3 / 32) * log (N : ℝ)) :=
  (by norm_num : (14938 : ℝ) ≤ 10^11).trans
    (sprintTailOrdinaryCutoffExp_large (logCutoff := (3 / 32) * log (N : ℝ)) (by linarith only [tail]))

theorem tailDistributionPredecessors_theta [GeneralizedRiemannHypothesis] {length : ℝ} {last : ℕ}
    (threshold : ℝ) (nonnegative : 0 ≤ threshold) :
    (∑ p ∈ (tailDistributionPredecessors length last).filter (fun p : ℕ => (p : ℝ) ≤ threshold),
      log (p : ℝ)) ≤ 1.25506 * threshold :=
  tail_predecessor_theta_upper _ (fun _ hp => (mem_filter.mp (mem_filter.mp hp).1).2.2) nonnegative

theorem tailDistributionLastPrime_below {length : ℝ} {last : ℕ}
    (member : last ∈ ordinaryPrimePrefix ⌊exp ((3 / 32) * length)⌋₊) :
    (last : ℝ) ≤ exp ((3 / 32) * length) :=
  (Nat.le_floor_iff (exp_pos _).le).mp (Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp member).1))

theorem tailDistributionChildMass_primeCounting {last : ℕ} :
    sprintTailTerminalChildMass (tailLastPrimeChildren last) ≤ (Nat.primeCounting last : ℝ) + 1 := by
  have included : tailLastPrimeChildren last ⊆ (range (last + 1)).filter Nat.Prime := by
    intro p hp
    obtain ⟨below, _, prime⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (mem_range.mp below).le), prime⟩
  have compare : (tailLastPrimeChildren last).card ≤ Nat.primeCounting last := by
    simpa [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range] using card_le_card included
  have lifted : ((tailLastPrimeChildren last).card : ℝ) ≤ Nat.primeCounting last := by exact_mod_cast compare
  exact (sprintTailTerminal_childMass_le_card (fun p hp =>
    (show 3 ≤ 11 by decide).trans (mem_filter.mp hp).2.1)).trans (add_le_add_left lifted 1)

/-- Connect the physical large-last-prime count to the proven large scalar shape. -/
theorem tailDistributionLargeActual_fiber [GeneralizedRiemannHypothesis] {N last : ℕ}
    (tail : 280 ≤ log (N : ℝ)) (large : 251 < last)
    (member : last ∈ ordinaryPrimePrefix ⌊exp ((3 / 32) * log (N : ℝ))⌋₊)
    (sample : ℕ → ℝ) (unit : ∀ p, 0 ≤ sample p ∧ sample p ≤ 1) :
    tailDistributionNonSingletonCount N last sample ≤
      sprintTailTerminalLargePrimeCutoff (log (N : ℝ)) ((19 / 40) / 0.9986) last *
        sprintTailTerminalLargePrimeShape (log (N : ℝ)) := by
  let length := log (N : ℝ)
  let effective : ℝ := (19 / 40) / 0.9986
  let cutoff := sprintTailTerminalLargePrimeCutoff length effective last
  let predecessors := tailDistributionPredecessors length last
  let angular := ∑ block ∈ tailEvenProducts predecessors 1, 1 / (∏ p ∈ block, (p : ℝ))
  have lastPrime := (mem_filter.mp member).2.2
  have lastPositive : (0 : ℝ) < last := Nat.cast_pos.mpr lastPrime.pos
  have lastUpper := tailDistributionLastPrime_below member
  have lengthPositive : 0 < log (N : ℝ) := by linarith only [tail]
  have effectiveLower : 0.475 ≤ effective := by norm_num [effective]
  have cutoffPositive : 0 < cutoff := by unfold cutoff sprintTailTerminalLargePrimeCutoff; positivity
  have logCutoff : 0 < log cutoff := (show 0 < 0.19375 * length from by positivity).trans_le
    (sprintTailTerminal_largePrimeCutoff_log effectiveLower lengthPositive.le lastPositive lastUpper)
  have cutoffLarge : 1 < cutoff := by
    rw [← exp_log cutoffPositive]
    exact one_lt_exp_iff.mpr logCutoff
  have tested (mark : ℕ) (eligible : mark = 1 ∨ mark ∈ ordinaryPrunedLowMarkIndices N)
      (earlier : List ℕ) (inFiber : earlier ∈ tailDistributionPreviousFiber N mark last sample) :
      ((mark * earlier.prod : ℕ) : ℝ) ≤ cutoff := by
    have markPositive : 0 < mark := by
      rcases eligible with rfl | exterior
      · decide
      · exact (tail_distribution_lowMark_support exterior).1.pos
    have structural := tailDistributionPreviousFiber_support tail markPositive sample unit inFiber
    exact (le_div_iff₀ (pow_pos lastPositive 3)).mpr (structural.2.2.2.2 (by omega)).le
  have counts := tailDistribution_rank_counts (minPairs := 1) tail sample unit
    (tailDistributionAfterHead_cutoffLarge tail) cutoffLarge tailDistributionPredecessors_theta tested
  have angularPositive : 0 ≤ angular := sum_nonneg (fun _ _ => by positivity)
  have angularBound : angular ≤ cosh (1.547 + log (length / 280)) - 1 :=
    tail_even_two_angular_le predecessors (tail_actual_predecessor_harmonic_le_large tail large.le lastUpper)
  unfold tailDistributionNonSingletonCount
  exact sprintTailTerminal_largePrime_fiber_le tail effectiveLower lastPositive lastUpper angularPositive angularBound
    counts.1 counts.2

#print axioms tailDistributionLargeActual_fiber

end
end UnifiedSievePilot
