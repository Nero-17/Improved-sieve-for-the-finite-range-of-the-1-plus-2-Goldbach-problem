import SprintCentralOrdinaryTripleFiber

namespace UnifiedSievePilot

open Finset
open scoped Classical BigOperators

noncomputable section

theorem centralOrdinary_nonSingleton_split {N last : ℕ} (sample : ℕ → ℝ) :
    tailDistributionNonSingletonCount N last sample =
      ((tailDistributionUnmarkedRank N last 2 sample).card : ℝ) +
        ((tailDistributionMarkedRank N last 2 sample).card : ℝ) / 2 +
        ((tailDistributionRootTriples N last sample).card : ℝ) +
        ((tailDistributionMarkedTriples N last sample).card : ℝ) / 2 := by
  let roots := tailDistributionUnmarkedRank N last 1 sample
  let marked := tailDistributionMarkedRank N last 1 sample
  have rootTriple : roots.filter (fun word => word.length = 3) = tailDistributionRootTriples N last sample := by
    ext word
    simp only [roots, tailDistributionUnmarkedRank, tailDistributionRootTriples, mem_filter]
    constructor
    · rintro ⟨⟨inside, _⟩, rank⟩
      exact ⟨inside, rank⟩
    · rintro ⟨inside, rank⟩
      exact ⟨⟨inside, by omega⟩, rank⟩
  have rootHigher : roots.filter (fun word => ¬word.length = 3) = tailDistributionUnmarkedRank N last 2 sample := by
    ext word
    simp only [roots, tailDistributionUnmarkedRank, mem_filter]
    constructor
    · rintro ⟨⟨inside, lower⟩, larger⟩
      have parity := (centralOrdinary_physicalFiber_structure inside).2.2.2.1
      change word.length % 2 = 1 at parity
      change 3 ≤ word.length at lower
      change word.length ≠ 3 at larger
      exact ⟨inside, show 5 ≤ word.length by omega⟩
    · rintro ⟨inside, lower⟩
      exact ⟨⟨inside, by omega⟩, by omega⟩
  have markTriple : marked.filter (fun entry => entry.2.length = 2) = tailDistributionMarkedTriples N last sample := by
    ext entry
    simp only [marked, tailDistributionMarkedRank, tailDistributionMarkedTriples, mem_filter]
    constructor
    · rintro ⟨⟨inside, _⟩, rank⟩
      exact ⟨inside, rank⟩
    · rintro ⟨inside, rank⟩
      exact ⟨⟨inside, by omega⟩, rank⟩
  have markHigher : marked.filter (fun entry => ¬entry.2.length = 2) = tailDistributionMarkedRank N last 2 sample := by
    ext entry
    obtain ⟨mark, word⟩ := entry
    simp only [marked, tailDistributionMarkedRank, mem_filter]
    constructor
    · rintro ⟨⟨inside, lower⟩, larger⟩
      have mark := tailDistributionMarkedFiber_mem.mp inside
      have parity := (centralOrdinary_physicalFiber_structure mark.2).2.2.2.1
      rw [ite_eq_right (tail_distribution_lowMark_support mark.1).1.ne_one] at parity
      exact ⟨inside, by omega⟩
    · rintro ⟨inside, lower⟩
      exact ⟨⟨inside, by omega⟩, by omega⟩
  have rootsCount := card_filter_add_card_filter_not (s := roots) (fun word => word.length = 3)
  have markedCount := card_filter_add_card_filter_not (s := marked) (fun entry => entry.2.length = 2)
  rw [rootTriple, rootHigher] at rootsCount
  rw [markTriple, markHigher] at markedCount
  have rootsReal := congrArg (fun count : ℕ => (count : ℝ)) rootsCount
  have markedReal := congrArg (fun count : ℕ => (count : ℝ)) markedCount
  push_cast at rootsReal markedReal
  change (roots.card : ℝ) + (marked.card : ℝ) / 2 = _
  linarith only [rootsReal, markedReal]

theorem centralOrdinary_markedTriple_split {N last : ℕ} (sample : ℕ → ℝ) (cutoff : ℝ) :
    ((tailDistributionMarkedTriples N last sample).card : ℝ) =
      (((tailDistributionMarkedTriples N last sample).filter (fun entry => (entry.1 : ℝ) ≤ cutoff)).card : ℝ) +
      (((tailDistributionMarkedTriples N last sample).filter (fun entry => cutoff < (entry.1 : ℝ))).card : ℝ) := by
  have count := card_filter_add_card_filter_not (s := tailDistributionMarkedTriples N last sample)
    (fun entry => (entry.1 : ℝ) ≤ cutoff)
  simp only [not_le] at count
  exact_mod_cast count.symm

#print axioms centralOrdinary_nonSingleton_split

end
end UnifiedSievePilot
