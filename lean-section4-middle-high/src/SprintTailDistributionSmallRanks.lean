import SprintTailDistributionMarkedTriple

namespace UnifiedSievePilot

open Finset Real
open scoped Classical

private theorem tail_word_length_three {word : List ℕ} (degree : word.length = 3) :
    ∃ a b c : ℕ, word = [a,b,c] := by
  cases word with
  | nil => simp at degree
  | cons a rest =>
    cases rest with
    | nil => simp at degree
    | cons b rest =>
      cases rest with
      | nil => simp at degree
      | cons c rest =>
        have zero : rest.length = 0 := by simp only [List.length_cons] at degree; omega
        rw [List.length_eq_zero_iff.mp zero]
        exact ⟨a,b,c,rfl⟩

private theorem tail_word_length_two {word : List ℕ} (degree : word.length = 2) :
    ∃ a b : ℕ, word = [a,b] := by
  cases word with
  | nil => simp at degree
  | cons a rest =>
    cases rest with
    | nil => simp at degree
    | cons b rest =>
      have zero : rest.length = 0 := by simp only [List.length_cons] at degree; omega
      rw [List.length_eq_zero_iff.mp zero]
      exact ⟨a,b,rfl⟩

/-- The unmarked three-letter prefixes embed in ordered triples of sieving
primes. No numerical prime-count saving is needed for this term. -/
theorem tail_unmarked_triples_count (primes : Finset ℕ) (words : Finset (List ℕ))
    (rank : ∀ w ∈ words, w.length = 3)
    (supported : ∀ w ∈ words, w.toFinset ⊆ primes) :
    words.card ≤ primes.card^3 := by
  let key (w : List ℕ) : ℕ × ℕ × ℕ := (w.headD 0, w.tail.headD 0, w.tail.tail.headD 0)
  have includes : words.image key ⊆ primes ×ˢ (primes ×ˢ primes) := by
    intro value member
    obtain ⟨word, present, rfl⟩ := mem_image.mp member
    have source := supported word present
    obtain ⟨a,b,c,rfl⟩ := tail_word_length_three (rank word present)
    exact mem_product.mpr ⟨source (by simp [key]), mem_product.mpr ⟨source (by simp [key]), source (by simp [key])⟩⟩
  have injective : Set.InjOn key (words : Set (List ℕ)) := by
    intro w hw other ho equal
    obtain ⟨a,b,c,rfl⟩ := tail_word_length_three (rank w hw)
    obtain ⟨d,e,f,rfl⟩ := tail_word_length_three (rank other ho)
    change (a,b,c) = (d,e,f) at equal
    simpa using equal
  have bound := card_le_card includes
  rw [card_image_of_injOn injective, card_product, card_product] at bound
  simpa only [pow_succ, pow_zero, one_mul, mul_assoc] using bound

/-- The marked two-letter sieving prefixes embed into their exact cubic
support with the independent exterior mark retained. -/
theorem tail_marked_triples_transport (primes marks : Finset ℕ) (entries : Finset (ℕ × List ℕ))
    {height : ℝ} (markIn : ∀ entry ∈ entries, entry.1 ∈ marks)
    (rank : ∀ entry ∈ entries, entry.2.length = 2)
    (supported : ∀ entry ∈ entries, entry.2.toFinset ⊆ primes)
    (ordered : ∀ entry ∈ entries, entry.2.Pairwise (· ≥ ·))
    (cubic : ∀ entry ∈ entries, (entry.1 : ℝ) * (entry.2.headD 0 : ℝ)^3 ≤ height) :
    entries.card ≤ (tailMarkedTriples primes marks height).card := by
  let key (entry : ℕ × List ℕ) : Σ _ : ℕ, ℕ × ℕ :=
    ⟨entry.2.headD 0, entry.2.tail.headD 0, entry.1⟩
  have includes : entries.image key ⊆ tailMarkedTriples primes marks height := by
    intro value member
    obtain ⟨⟨mark, word⟩, present, rfl⟩ := mem_image.mp member
    have options := supported (mark,word) present
    have chain := ordered (mark,word) present
    have gate := cubic (mark,word) present
    obtain ⟨a,b,rfl⟩ := tail_word_length_two (rank (mark,word) present)
    have smaller : b ≤ a := (List.pairwise_cons.mp chain).1 b (by simp)
    unfold tailMarkedTriples
    exact mem_sigma.mpr ⟨options (by simp [key]), mem_product.mpr ⟨mem_filter.mpr ⟨options (by simp [key]), smaller⟩,
      mem_filter.mpr ⟨markIn _ present, gate⟩⟩⟩
  have injective : Set.InjOn key (entries : Set (ℕ × List ℕ)) := by
    rintro ⟨mark,word⟩ inside ⟨otherMark,otherWord⟩ otherInside equal
    obtain ⟨a,b,rfl⟩ := tail_word_length_two (rank (mark,word) inside)
    obtain ⟨c,d,rfl⟩ := tail_word_length_two (rank (otherMark,otherWord) otherInside)
    have sameFirst : a = c := congrArg Sigma.fst equal
    have sameSecond : (b,mark) = (d,otherMark) := congrArg (fun value : Σ _ : ℕ, ℕ × ℕ => value.2) equal
    have sameLast : b = d := congrArg Prod.fst sameSecond
    have sameMark : mark = otherMark := congrArg Prod.snd sameSecond
    simp [sameFirst, sameLast, sameMark]
  have bound := card_le_card includes
  rw [card_image_of_injOn injective] at bound
  exact bound

#print axioms tail_unmarked_triples_count
#print axioms tail_marked_triples_transport

end UnifiedSievePilot
