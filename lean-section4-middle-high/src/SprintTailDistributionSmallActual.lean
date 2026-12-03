import SprintTailDistributionPhysicalTriples
import SprintTailDistributionFiniteAverage
import SprintTailTerminalSmallPrimeFiber

namespace UnifiedSievePilot

open Finset Real ChenSections
open scoped Classical BigOperators

noncomputable section

def tailDistributionSampleCharge (sample : ℕ → ℝ) (last : ℕ) : ℝ :=
  (tailLastPrimeLabel last : ℝ) / (1 - (centralLastPrimeDensity last : ℝ) * sample last)

theorem tailDistributionSampleCharge_actual (sample : ℕ → ℝ) (last : ℕ) :
    tailDistributionSampleCharge sample last =
       (3 * 0.7397 / (0.9987 * ordinaryPrimeVolumeBefore (last : ℝ))) /
          (1 - sample last / ((last : ℝ) - 1)) := by
  unfold tailDistributionSampleCharge centralLastPrimeDensity
  rw [tail_lastPrimeLabel_real]
  push_cast
  congr 2
  ring

theorem tailDistributionNonSingletonCount_partition [GeneralizedRiemannHypothesis] {N last : ℕ}
    (tail : 280 ≤ log (N : ℝ)) (sample : ℕ → ℝ) (unit : ∀ p, 0 ≤ sample p ∧ sample p ≤ 1) :
    tailDistributionNonSingletonCount N last sample =
      ((tailDistributionUnmarkedRank N last 2 sample).card : ℝ) +
      ((tailDistributionRootTriples N last sample).card : ℝ) +
      (((tailDistributionMarkedRank N last 2 sample).card : ℝ) +
        ((tailDistributionMarkedTriples N last sample).card : ℝ)) / 2 := by
  have unionRoot : tailDistributionUnmarkedRank N last 2 sample ∪ tailDistributionRootTriples N last sample =
      tailDistributionUnmarkedRank N last 1 sample := by
    ext word
    simp only [mem_union, tailDistributionUnmarkedRank, tailDistributionRootTriples, mem_filter]
    constructor
    · rintro (⟨inFiber, lower⟩ | ⟨inFiber, rank⟩) <;> exact ⟨inFiber, by omega⟩
    · rintro ⟨inFiber, lower⟩
      have facts := tailDistributionPreviousFiber_support (mark := 1) tail (by decide) sample unit inFiber
      have parity : word.length % 2 = 1 := by simpa using facts.2.2.1
      by_cases rank : word.length = 3
      · exact Or.inr ⟨inFiber, rank⟩
      · exact Or.inl ⟨inFiber, by omega⟩
  have disjointRoot : Disjoint (tailDistributionUnmarkedRank N last 2 sample)
      (tailDistributionRootTriples N last sample) := by
    apply disjoint_left.mpr
    intro word high three
    have highRank := (mem_filter.mp high).2
    have degree := (mem_filter.mp three).2
    omega
  have unionMark : tailDistributionMarkedRank N last 2 sample ∪ tailDistributionMarkedTriples N last sample =
      tailDistributionMarkedRank N last 1 sample := by
    ext entry
    rcases entry with ⟨mark,word⟩
    simp only [mem_union, tailDistributionMarkedRank, tailDistributionMarkedTriples, mem_filter]
    constructor
    · rintro (⟨inFiber, lower⟩ | ⟨inFiber, rank⟩) <;> exact ⟨inFiber, by omega⟩
    · rintro ⟨inFiber, lower⟩
      obtain ⟨eligible, inPrevious⟩ := tailDistributionMarkedFiber_mem.mp inFiber
      have primality := (tail_distribution_lowMark_support eligible).1
      have facts := tailDistributionPreviousFiber_support tail primality.pos sample unit inPrevious
      have parity : word.length % 2 = 0 := by simpa only [if_neg primality.ne_one] using facts.2.2.1
      by_cases rank : word.length = 2
      · exact Or.inr ⟨inFiber, rank⟩
      · exact Or.inl ⟨inFiber, by omega⟩
  have disjointMark : Disjoint (tailDistributionMarkedRank N last 2 sample)
      (tailDistributionMarkedTriples N last sample) := by
    apply disjoint_left.mpr
    intro entry high three
    have highRank := (mem_filter.mp high).2
    have degree := (mem_filter.mp three).2
    omega
  unfold tailDistributionNonSingletonCount
  rw [← unionRoot, ← unionMark, card_union_of_disjoint disjointRoot, card_union_of_disjoint disjointMark]
  push_cast
  rfl

/-- Connect the true small-last-prime rank split to its drawn cutoff and
the verified small-r scalar shape. -/
theorem tailDistributionSmallActual_fiber [GeneralizedRiemannHypothesis] {N last : ℕ}
    (tail : 280 ≤ log (N : ℝ)) (small : last ∈ tailLastPrimeFinite)
    (member : last ∈ ordinaryPrimePrefix ⌊exp ((3 / 32) * log (N : ℝ))⌋₊)
    (sample : ℕ → ℝ) (unit : ∀ p, 0 ≤ sample p ∧ sample p ≤ 1) :
    tailDistributionNonSingletonCount N last sample ≤
      sprintTailTerminalSmallPrimeCutoff (log (N : ℝ)) ((19 / 40) / 0.9986)
        (tailDistributionSampleCharge sample last) *
          sprintTailTerminalSmallPrimeShape ((19 / 40) / 0.9986) (log (N : ℝ)) := by
  let length := log (N : ℝ)
  let effective : ℝ := (19 / 40) / 0.9986
  let charge := tailDistributionSampleCharge sample last
  let cutoff := sprintTailTerminalSmallPrimeCutoff length effective charge
  let predecessors := tailDistributionPredecessors length last
  let angular := ∑ block ∈ tailEvenProducts predecessors 2, 1 / (∏ p ∈ block, (p : ℝ))
  have lastLower := (mem_filter.mp small).2.1
  have lastUpper := tailDistributionLastPrime_below member
  have chargeUpper : charge ≤ 17 := by
    have cap := (tail_finiteLastCharge_le small (unit last)).2
    unfold charge tailDistributionSampleCharge centralLastPrimeDensity
    push_cast
    convert cap using 2 <;> ring
  have cutoffLarge : 1 < cutoff := by
    unfold cutoff sprintTailTerminalSmallPrimeCutoff
    apply one_lt_exp_iff.mpr
    unfold effective length
    linarith only [chargeUpper, tail]
  have tested (mark : ℕ) (eligible : mark = 1 ∨ mark ∈ ordinaryPrunedLowMarkIndices N)
      (earlier : List ℕ) (inFiber : earlier ∈ tailDistributionPreviousFiber N mark last sample) :
      ((mark * earlier.prod : ℕ) : ℝ) ≤ cutoff := by
    have markPositive : 0 < mark := by
      rcases eligible with rfl | exterior
      · decide
      · exact (tail_distribution_lowMark_support exterior).1.pos
    have structural := tailDistributionPreviousFiber_support tail markPositive sample unit inFiber
    unfold cutoff sprintTailTerminalSmallPrimeCutoff charge
    rw [tailDistributionSampleCharge_actual]
    exact structural.2.2.2.1.le
  have counts := tailDistribution_rank_counts (minPairs := 2) tail sample unit
    (tailDistributionAfterHead_cutoffLarge tail) cutoffLarge tailDistributionPredecessors_theta tested
  have angularNN : 0 ≤ angular := sum_nonneg (fun _ _ => by positivity)
  have angularBound : angular ≤ sprintTailCoshRemainder (2.264 + log (length / 280)) :=
    tail_even_four_angular_le predecessors (tail_actual_predecessor_harmonic_le_small tail lastLower lastUpper)
  rw [tailDistributionNonSingletonCount_partition tail sample unit]
  exact sprintTailTerminal_smallPrime_fiber_le tail (by norm_num [effective]) chargeUpper angularNN angularBound
    counts.1 counts.2 (tailDistributionRootTriple_count (last := last) tail sample unit)
    (tailDistributionMarkedTriple_count tail lastLower sample unit)

#print axioms tailDistributionSmallActual_fiber

end
end UnifiedSievePilot
