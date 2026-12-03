import SprintTailDistributionPhysicalFibers
import SprintTailDistributionRankTransport

namespace UnifiedSievePilot

open Finset Real ChenSections
open scoped Classical BigOperators

noncomputable section

def tailDistributionUnmarkedRank (N last minPairs : ℕ) (sample : ℕ → ℝ) : Finset (List ℕ) :=
  (tailDistributionPreviousFiber N 1 last sample).filter fun earlier => 2 * minPairs + 1 ≤ earlier.length

def tailDistributionMarkedRank (N last minPairs : ℕ) (sample : ℕ → ℝ) : Finset (ℕ × List ℕ) :=
  (tailDistributionMarkedFiber N last sample).filter fun entry => 2 * minPairs ≤ entry.2.length

private theorem tail_predecessor_prime {length : ℝ} {last p : ℕ}
    (member : p ∈ tailDistributionPredecessors length last) : p.Prime :=
  (mem_filter.mp (mem_filter.mp member).1).2.2

/-- The actual rank counts inherit both the unmarked smooth-product split
and the marked exterior-prime fiber estimate. -/
theorem tailDistribution_rank_counts [GeneralizedRiemannHypothesis]
    {N last minPairs : ℕ} (tail : 280 ≤ log (N : ℝ)) (sample : ℕ → ℝ)
    (unit : ∀ p, 0 ≤ sample p ∧ sample p ≤ 1) {cutoff coefficient : ℝ}
    (heightLarge : 14938 ≤ exp ((3 / 32) * log (N : ℝ))) (cutoffLarge : 1 < cutoff)
    (theta : ∀ threshold : ℝ, 0 ≤ threshold →
      (∑ p ∈ (tailDistributionPredecessors (log (N : ℝ)) last).filter (fun p : ℕ => (p : ℝ) ≤ threshold),
        log (p : ℝ)) ≤ coefficient * threshold)
    (tested : ∀ mark, mark = 1 ∨ mark ∈ ordinaryPrunedLowMarkIndices N →
      ∀ earlier ∈ tailDistributionPreviousFiber N mark last sample,
        ((mark * earlier.prod : ℕ) : ℝ) ≤ cutoff) :
    let predecessors := tailDistributionPredecessors (log (N : ℝ)) last
    let evenMass := ∑ block ∈ tailEvenProducts predecessors minPairs, 1 / (∏ p ∈ block, (p : ℝ))
    ((tailDistributionUnmarkedRank N last minPairs sample).card : ℝ) ≤
      cutoff ^ (9 / 10 : ℝ) + 1 + coefficient * cutoff * evenMass / ((9 / 10) * log cutoff) ∧
    ((tailDistributionMarkedRank N last minPairs sample).card : ℝ) ≤
      (1.058 * cutoff / ((3 / 32) * log (N : ℝ))) * evenMass := by
  dsimp only
  have unmarked (w : List ℕ) (hw : w ∈ tailDistributionUnmarkedRank N last minPairs sample) :=
    tailDistributionPreviousFiber_support (mark := 1) tail (by decide) sample unit (mem_filter.mp hw).1
  have actualMark (entry : ℕ × List ℕ) (member : entry ∈ tailDistributionMarkedRank N last minPairs sample) :
      entry.1 ∈ ordinaryPrunedLowMarkIndices N ∧ entry.2 ∈ tailDistributionPreviousFiber N entry.1 last sample := by
    rcases entry with ⟨mark, word⟩
    exact tailDistributionMarkedFiber_mem.mp (mem_filter.mp member).1
  have marked (entry : ℕ × List ℕ) (member : entry ∈ tailDistributionMarkedRank N last minPairs sample) :=
    tailDistributionPreviousFiber_support tail
      (tail_distribution_lowMark_support (actualMark entry member).1).1.pos sample unit (actualMark entry member).2
  constructor
  · apply tail_unmarked_words_count _ _ (length := log (N : ℝ)) cutoffLarge
      (fun p hp => tail_predecessor_prime hp) theta
    · exact fun w hw => (unmarked w hw).1
    · exact fun w hw => (unmarked w hw).2.1
    · intro w hw
      exact ⟨(mem_filter.mp hw).2, by simpa using (unmarked w hw).2.2.1⟩
    · intro w hw
      simpa only [one_mul] using tested 1 (Or.inl rfl) w (mem_filter.mp hw).1
  · apply tail_marked_words_count _ (ordinaryPrunedLowMarkIndices N) _ (length := log (N : ℝ)) heightLarge
      (by linarith only [tail]) (le_of_lt (zero_lt_one.trans cutoffLarge)) (fun p hp => tail_predecessor_prime hp)
      (fun q hq => ⟨(tail_distribution_lowMark_support hq).1, (tail_distribution_lowMark_support hq).2.1⟩)
    · exact fun entry member => (marked entry member).1
    · exact fun entry member => (actualMark entry member).1
    · exact fun entry member => (marked entry member).2.1
    · intro entry member
      have valid := (tail_distribution_lowMark_support (actualMark entry member).1).1.ne_one
      exact ⟨(mem_filter.mp member).2, by simpa only [if_neg valid] using (marked entry member).2.2.1⟩
    · exact fun entry member => tested entry.1 (Or.inr (actualMark entry member).1) entry.2 (actualMark entry member).2

#print axioms tailDistribution_rank_counts

end
end UnifiedSievePilot
