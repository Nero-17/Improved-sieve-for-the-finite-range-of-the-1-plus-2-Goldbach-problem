import SprintTailDistributionMarkedFive
import SprintTailTerminalSupportCount

namespace UnifiedSievePilot

open Finset Real ChenSections
open scoped Classical BigOperators

private theorem tail_physical_word_order {length : ℝ} {word : List ℕ}
    (member : word ∈ ordinaryPhysicalDivisors length) : word.Nodup ∧ word.Pairwise (· ≥ ·) := by
  have block := (ordinaryPhysicalDivisors_iff_sublist length word).mp member
  exact ⟨(sort_nodup _ _).sublist block, (pairwise_sort _ _).sublist block⟩

private theorem tail_physical_word_key {length : ℝ} {left right : List ℕ}
    (physicalLeft : left ∈ ordinaryPhysicalDivisors length)
    (physicalRight : right ∈ ordinaryPhysicalDivisors length) (same : left.toFinset = right.toFinset) :
    left = right := by
  obtain ⟨ld, ls⟩ := tail_physical_word_order physicalLeft
  obtain ⟨rd, rs⟩ := tail_physical_word_order physicalRight
  exact List.Perm.eq_of_pairwise (fun _ _ _ _ larger smaller => le_antisymm smaller larger) ls rs
    (List.perm_of_nodup_nodup_toFinset_eq ld rd same)

private theorem tail_physical_word_product {length : ℝ} {word : List ℕ}
    (member : word ∈ ordinaryPhysicalDivisors length) :
    (∏ p ∈ word.toFinset, (p : ℝ)) = (word.prod : ℕ) := by
  rw [← Nat.cast_prod, List.prod_toFinset _ (tail_physical_word_order member).1]
  simp

/-- Transport actual unmarked predecessor words to the squarefree odd rank
count, including the distinct natural-product count for short products. -/
theorem tail_unmarked_words_count [GeneralizedRiemannHypothesis]
    (predecessors : Finset ℕ) (words : Finset (List ℕ)) {length cutoff constant : ℝ} {minPairs : ℕ}
    (cutoffLarge : 1 < cutoff) (allPrime : ∀ p ∈ predecessors, p.Prime)
    (theta : ∀ threshold : ℝ, 0 ≤ threshold →
      (∑ p ∈ predecessors.filter (fun p : ℕ => (p : ℝ) ≤ threshold), log (p : ℝ)) ≤ constant * threshold)
    (physical : ∀ word ∈ words, word ∈ ordinaryPhysicalDivisors length)
    (supported : ∀ word ∈ words, word.toFinset ⊆ predecessors)
    (rank : ∀ word ∈ words, 2 * minPairs + 1 ≤ word.length ∧ word.length % 2 = 1)
    (tested : ∀ word ∈ words, (word.prod : ℝ) ≤ cutoff) :
    (words.card : ℝ) ≤ cutoff ^ (9 / 10 : ℝ) + 1 +
      constant * cutoff * (∑ block ∈ tailEvenProducts predecessors minPairs,
        1 / (∏ p ∈ block, (p : ℝ))) / ((9 / 10) * log cutoff) := by
  let small := words.filter (fun word : List ℕ => ((word.prod : ℕ) : ℝ) ≤ cutoff ^ (9 / 10 : ℝ))
  let large := words.filter (fun word : List ℕ => ¬((word.prod : ℕ) : ℝ) ≤ cutoff ^ (9 / 10 : ℝ))
  have smallCard : (small.card : ℝ) ≤ cutoff ^ (9 / 10 : ℝ) + 1 := by
    let tagged := small.image (fun word => (1, word))
    have count := sprintTailTerminal_distinctProduct_card (length := length)
      (bound := cutoff ^ (9 / 10 : ℝ)) tagged
      (fun entry present => by
        obtain ⟨word, inSmall, rfl⟩ := mem_image.mp present
        exact physical word (mem_filter.mp inSmall).1) (fun entry present => by
          obtain ⟨word, inSmall, rfl⟩ := mem_image.mp present
          exact Or.inl rfl) (by positivity) (fun entry present => by
            obtain ⟨word, inSmall, rfl⟩ := mem_image.mp present
            simpa only [one_mul] using (mem_filter.mp inSmall).2)
    rwa [show tagged.card = small.card from card_image_of_injOn (fun _ _ _ _ equal => congrArg Prod.snd equal)] at count
  have allPrimesPositive (p : ℕ) (hp : p ∈ predecessors) : 1 ≤ p := (allPrime p hp).one_le
  have largeCard : (large.card : ℝ) ≤
      constant * cutoff * (∑ block ∈ tailEvenProducts predecessors minPairs,
        1 / (∏ p ∈ block, (p : ℝ))) / ((9 / 10) * log cutoff) := by
    have included : large.image List.toFinset ⊆ (tailOddProducts predecessors cutoff minPairs).filter
        (fun block : Finset ℕ => cutoff ^ (9 / 10 : ℝ) < ∏ p ∈ block, (p : ℝ)) := by
      intro block hb
      obtain ⟨word, inLarge, rfl⟩ := mem_image.mp hb
      have inWords := (mem_filter.mp inLarge).1
      have wordPhysical := physical word inWords
      have size := List.toFinset_card_of_nodup (tail_physical_word_order wordPhysical).1
      have product := tail_physical_word_product wordPhysical
      apply mem_filter.mpr
      constructor
      · apply mem_filter.mpr
        exact ⟨mem_powerset.mpr (supported word inWords), by rw [size]; exact (rank word inWords).1,
          by rw [size]; exact (rank word inWords).2,
          by rw [product]; exact tested word inWords⟩
      · rw [product]
        exact lt_of_not_ge ((mem_filter.mp inLarge).2)
    have inj : Set.InjOn List.toFinset (large : Set (List ℕ)) := by
      intro left leftIn right rightIn same
      exact tail_physical_word_key (physical left (mem_filter.mp leftIn).1)
        (physical right (mem_filter.mp rightIn).1) same
    have cardinal := card_le_card included
    rw [card_image_of_injOn inj] at cardinal
    exact (Nat.cast_le.mpr cardinal).trans
      (tail_odd_products_large_count_upper predecessors cutoffLarge allPrimesPositive theta)
  have cards : small.card + large.card = words.card := by
    have apart : Disjoint small large := disjoint_left.mpr (fun word inSmall inLarge =>
      (mem_filter.mp inLarge).2 (mem_filter.mp inSmall).2)
    have combined : small ∪ large = words := by
      ext word
      constructor
      · intro membership
        rcases mem_union.mp membership with short | long
        · exact (mem_filter.mp short).1
        · exact (mem_filter.mp long).1
      · intro membership
        by_cases below : ((word.prod : ℕ) : ℝ) ≤ cutoff ^ (9 / 10 : ℝ)
        · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨membership, below⟩))
        · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨membership, below⟩))
    rw [← card_union_of_disjoint apart, combined]
  have count : (words.card : ℝ) = (small.card : ℝ) + (large.card : ℝ) := by
    exact_mod_cast cards.symm
  rw [count]
  exact add_le_add smallCard largeCard

/-- The corresponding map for a marked word retains its exterior mark and
uses the even residual of sieving predecessors as its exact fibers. -/
theorem tail_marked_words_count [GeneralizedRiemannHypothesis]
    (predecessors marks : Finset ℕ) (entries : Finset (ℕ × List ℕ)) {length cutoff : ℝ} {minPairs : ℕ}
    (heightLarge : 14938 ≤ exp ((3 / 32) * length))
    (logHeight : 105 / 4 ≤ (3 / 32) * length) (cutoffNonnegative : 0 ≤ cutoff)
    (allPrime : ∀ p ∈ predecessors, p.Prime)
    (allMarks : ∀ q ∈ marks, q.Prime ∧ exp ((3 / 32) * length) < (q : ℝ))
    (physical : ∀ entry ∈ entries, entry.2 ∈ ordinaryPhysicalDivisors length)
    (markIn : ∀ entry ∈ entries, entry.1 ∈ marks)
    (supported : ∀ entry ∈ entries, entry.2.toFinset ⊆ predecessors)
    (rank : ∀ entry ∈ entries, 2 * minPairs ≤ entry.2.length ∧ entry.2.length % 2 = 0)
    (tested : ∀ entry ∈ entries, ((entry.1 * entry.2.prod : ℕ) : ℝ) ≤ cutoff) :
    (entries.card : ℝ) ≤ (1.058 * cutoff / ((3 / 32) * length)) *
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
  simpa only [log_exp] using tail_marked_odd_count (minPairs := minPairs) predecessors marks heightLarge
    (by rwa [log_exp]) cutoffNonnegative (fun p member => (allPrime p member).one_le) allMarks

#print axioms tail_unmarked_words_count
#print axioms tail_marked_words_count

end UnifiedSievePilot
