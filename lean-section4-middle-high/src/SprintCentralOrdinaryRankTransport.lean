import SprintTailDistributionRankTransport
import Batteries.Tactic.OpenPrivate
import SprintCentralOrdinaryRankCounts

namespace UnifiedSievePilot

open Finset Real ChenSections
open scoped BigOperators

open private tail_physical_word_order tail_physical_word_product tail_physical_word_key
  from SprintTailDistributionRankTransport

noncomputable section

/-- The actual unmarked terminal predecessors inject into the sharp
odd-product Abel count. -/
theorem centralOrdinary_unmarked_words_count
    (predecessors : Finset ℕ) (words : Finset (List ℕ)) {length cutoff constant : ℝ}
    {minPairs : ℕ} (cutoffPositive : 0 < cutoff) (height : 4 < log cutoff)
    (allPrime : ∀ p ∈ predecessors, p.Prime)
    (theta : ∀ threshold : ℝ, 0 ≤ threshold →
      (∑ p ∈ predecessors.filter (fun p : ℕ => (p : ℝ) ≤ threshold), log (p : ℝ)) ≤ constant * threshold)
    (physical : ∀ word ∈ words, word ∈ ordinaryPhysicalDivisors length)
    (supported : ∀ word ∈ words, word.toFinset ⊆ predecessors)
    (rank : ∀ word ∈ words, 2 * minPairs + 1 ≤ word.length ∧ word.length % 2 = 1)
    (tested : ∀ word ∈ words, (word.prod : ℝ) ≤ cutoff) :
    (words.card : ℝ) ≤ sqrt cutoff +
      constant * cutoff * (∑ block ∈ tailEvenProducts predecessors minPairs,
        1 / (∏ p ∈ block, (p : ℝ))) *
        (3 / (4 * log cutoff) + 1 / (4 * (log cutoff - 4))) := by
  classical
  have included : words.image List.toFinset ⊆ tailOddProducts predecessors cutoff minPairs := by
    intro block hb
    obtain ⟨word, inWords, rfl⟩ := mem_image.mp hb
    have wordPhysical := physical word inWords
    have size := List.toFinset_card_of_nodup (tail_physical_word_order wordPhysical).1
    have product := tail_physical_word_product wordPhysical
    apply mem_filter.mpr
    exact ⟨mem_powerset.mpr (supported word inWords), by rw [size]; exact (rank word inWords).1,
      by rw [size]; exact (rank word inWords).2, by rw [product]; exact tested word inWords⟩
  have injective : Set.InjOn List.toFinset (words : Set (List ℕ)) := by
    intro left inLeft right inRight equal
    exact tail_physical_word_key (physical left inLeft) (physical right inRight) equal
  have cardinal := card_le_card included
  rw [card_image_of_injOn injective] at cardinal
  exact (Nat.cast_le.mpr cardinal).trans
    (centralOdd_products_count predecessors height cutoffPositive allPrime theta)

/-- The corresponding map for a marked word retains its exterior mark and
uses the even residual of sieving predecessors as its exact fibers. -/
theorem centralOrdinary_marked_words_count [GeneralizedRiemannHypothesis]
    (predecessors marks : Finset ℕ) (entries : Finset (ℕ × List ℕ)) {length cutoff : ℝ} {minPairs : ℕ}
    (heightLarge : 4500 ≤ exp ((3 / 32) * length))
    (cutoffNonnegative : 0 ≤ cutoff)
    (allPrime : ∀ p ∈ predecessors, p.Prime)
    (allMarks : ∀ q ∈ marks, q.Prime ∧ exp ((3 / 32) * length) < (q : ℝ))
    (physical : ∀ entry ∈ entries, entry.2 ∈ ordinaryPhysicalDivisors length)
    (markIn : ∀ entry ∈ entries, entry.1 ∈ marks)
    (supported : ∀ entry ∈ entries, entry.2.toFinset ⊆ predecessors)
    (rank : ∀ entry ∈ entries, 2 * minPairs ≤ entry.2.length ∧ entry.2.length % 2 = 0)
    (tested : ∀ entry ∈ entries, ((entry.1 * entry.2.prod : ℕ) : ℝ) ≤ cutoff) :
    (entries.card : ℝ) ≤ (cutoff / ((3 / 32) * length)) *
      (∑ block ∈ tailEvenProducts predecessors minPairs, 1 / (∏ p ∈ block, (p : ℝ))) := by
  let key (entry : ℕ × List ℕ) : (Σ _ : Finset ℕ, ℕ) := ⟨entry.2.toFinset, entry.1⟩
  have included : entries.image key ⊆ tailMarkedEvenProducts predecessors marks cutoff minPairs := by
    intro candidate member
    obtain ⟨entry, previous, rfl⟩ := mem_image.mp member
    obtain ⟨distinct, _⟩ := tail_physical_word_order (physical entry previous)
    unfold tailMarkedEvenProducts
    apply mem_sigma.mpr
    constructor
    · apply mem_filter.mpr
      refine ⟨mem_powerset.mpr (supported entry previous), ?_⟩
      simpa only [key, List.toFinset_card_of_nodup distinct] using rank entry previous
    · apply mem_filter.mpr
      refine ⟨markIn entry previous, ?_⟩
      simpa only [key, tail_physical_word_product (physical entry previous), Nat.cast_mul] using tested entry previous
  have inj : Set.InjOn key (entries : Set (ℕ × List ℕ)) := by
    intro left leftIn right rightIn equal
    apply Prod.ext
    · exact congrArg (fun tag : Σ _ : Finset ℕ, ℕ => tag.2) equal
    · exact tail_physical_word_key (physical left leftIn) (physical right rightIn) (congrArg Sigma.fst equal)
  have cardinal := card_le_card included
  rw [card_image_of_injOn inj] at cardinal
  apply (Nat.cast_le.mpr cardinal).trans
  simpa only [log_exp] using centralMarked_even_products_count (minPairs := minPairs) predecessors marks heightLarge
    cutoffNonnegative (fun p member => (allPrime p member).one_le) allMarks

#print axioms centralOrdinary_unmarked_words_count
#print axioms centralOrdinary_marked_words_count

end
end UnifiedSievePilot


