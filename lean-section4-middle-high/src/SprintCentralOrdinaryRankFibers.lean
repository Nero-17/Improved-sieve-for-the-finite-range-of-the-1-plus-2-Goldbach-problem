import SprintCentralOrdinaryRankTransport
import SprintCentralOrdinaryNormalizedCount
import SprintCentralOrdinaryPhysicalFibers
import SprintTailDistributionFiberCounts

namespace UnifiedSievePilot

open Finset Real ChenSections
open scoped Classical BigOperators

noncomputable section

theorem centralOrdinary_normalized_rank_fibers [GeneralizedRiemannHypothesis]
    {N last minPairs : ℕ} (sample : ℕ → ℝ) {cutoff level : ℝ}
    (heightLarge : 4500 ≤ exp ((3 / 32) * log (N : ℝ)))
    (cutoffPositive : 0 < cutoff) (levelLarge : 4 < level) (levelBound : level ≤ log cutoff)
    (tested : ∀ mark, mark = 1 ∨ mark ∈ ordinaryPrunedLowMarkIndices N →
      ∀ word ∈ tailDistributionPreviousFiber N mark last sample,
        ((mark * word.prod : ℕ) : ℝ) ≤ cutoff) :
    let length := log (N : ℝ)
    let predecessors := tailDistributionPredecessors length last
    let residualMass := ∑ block ∈ tailEvenProducts predecessors minPairs, 1 / (∏ p ∈ block, (p : ℝ))
    (((tailDistributionUnmarkedRank N last minPairs sample).card : ℝ) +
        ((tailDistributionMarkedRank N last minPairs sample).card : ℝ) / 2) / cutoff ≤
      exp (-level / 2) +
        (1.02 * centralOrdinaryLogCountPrice level + 1 / (2 * ((3 / 32) * length))) * residualMass := by
  intro length predecessors residualMass
  have prime (p : ℕ) (member : p ∈ predecessors) : p.Prime :=
    (mem_filter.mp (mem_filter.mp member).1).2.2
  have root (word : List ℕ) (member : word ∈ tailDistributionUnmarkedRank N last minPairs sample) :=
    centralOrdinary_physicalFiber_structure (mem_filter.mp member).1
  have initial (entry : ℕ × List ℕ) (member : entry ∈ tailDistributionMarkedRank N last minPairs sample) :
      entry.1 ∈ ordinaryPrunedLowMarkIndices N ∧ entry.2 ∈ tailDistributionPreviousFiber N entry.1 last sample := by
    rcases entry with ⟨mark, word⟩
    exact tailDistributionMarkedFiber_mem.mp (mem_filter.mp member).1
  have marked (entry : ℕ × List ℕ) (member : entry ∈ tailDistributionMarkedRank N last minPairs sample) :=
    centralOrdinary_physicalFiber_structure (initial entry member).2
  have rootCount :
      ((tailDistributionUnmarkedRank N last minPairs sample).card : ℝ) ≤ sqrt cutoff +
        1.02 * cutoff * residualMass * centralOrdinaryLogCountPrice (log cutoff) := by
    apply centralOrdinary_unmarked_words_count predecessors _ (length := length)
      cutoffPositive (levelLarge.trans_le levelBound) prime (centralOrdinary_primeLogSumBound predecessors prime)
    · exact fun w hw => (root w hw).2.1
    · exact fun w hw => (root w hw).2.2.1
    · intro w hw
      exact ⟨(mem_filter.mp hw).2, by simpa using (root w hw).2.2.2.1⟩
    · intro w hw
      simpa only [one_mul] using tested 1 (Or.inl rfl) w (mem_filter.mp hw).1
  have markedCount :
      ((tailDistributionMarkedRank N last minPairs sample).card : ℝ) ≤
        cutoff / ((3 / 32) * length) * residualMass := by
    apply centralOrdinary_marked_words_count predecessors (ordinaryPrunedLowMarkIndices N) _ (length := length)
      heightLarge cutoffPositive.le prime
      (fun q hq => ⟨(tail_distribution_lowMark_support hq).1, (tail_distribution_lowMark_support hq).2.1⟩)
    · exact fun entry member => (marked entry member).2.1
    · exact fun entry member => (initial entry member).1
    · exact fun entry member => (marked entry member).2.2.1
    · intro entry member
      have valid := (tail_distribution_lowMark_support (initial entry member).1).1.ne_one
      exact ⟨(mem_filter.mp member).2, by simpa only [if_neg valid] using (marked entry member).2.2.2.1⟩
    · exact fun entry member => tested entry.1 (Or.inr (initial entry member).1) entry.2 (initial entry member).2
  have massNonnegative : 0 ≤ residualMass := sum_nonneg (fun _ _ => by positivity)
  exact (centralOrdinary_normalized_count_of_bounds (height := exp ((3 / 32) * length))
    cutoffPositive levelLarge levelBound massNonnegative rootCount (by simpa only [log_exp] using markedCount)).trans_eq
    (by rw [log_exp])

theorem centralOrdinary_predecessor_harmonic_eq (length : ℝ) (last : ℕ) (large : 7 < last) :
    (∑ p ∈ tailDistributionPredecessors length last, 1 / (p : ℝ)) =
      ChenSections.MiddleRevised.reciprocalPrimeMass (last : ℝ) (exp ((3 / 32) * length)) := by
  unfold ChenSections.MiddleRevised.reciprocalPrimeMass tailDistributionPredecessors ordinaryPrimePrefix
  rw [Nat.floor_natCast]
  congr 1
  ext p
  simp only [mem_filter, mem_range, Finset.mem_Ioc]
  constructor
  · rintro ⟨⟨bounded, _, prime⟩, bigger⟩
    exact ⟨⟨bigger, Nat.lt_succ_iff.mp bounded⟩, prime⟩
  · rintro ⟨⟨bigger, bounded⟩, prime⟩
    exact ⟨⟨Nat.lt_succ_iff.mpr bounded, large.trans bigger, prime⟩, bigger⟩

#print axioms centralOrdinary_normalized_rank_fibers
#print axioms centralOrdinary_predecessor_harmonic_eq

end
end UnifiedSievePilot
