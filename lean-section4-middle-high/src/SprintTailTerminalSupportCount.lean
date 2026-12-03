import SprintTailTerminalWord

namespace UnifiedSievePilot

open Finset Real
open ChenSections.LowerSwitchedProofCharacters (modulus)
open scoped Classical

noncomputable section

private theorem tail_word_prime_below {length : ℝ} {word : List ℕ}
    (member : word ∈ ordinaryPhysicalDivisors length) {p : ℕ} (inWord : p ∈ word) :
    p.Prime ∧ (p : ℝ) ≤ exp ((3 / 32) * length) := by
  have sublist := (ordinaryPhysicalDivisors_iff_sublist length word).mp member
  have included := (mem_sort _).mp (sublist.subset inWord)
  have pFloor := Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp included).1)
  exact ⟨(ordinaryPhysicalDivisors_prime member inWord).2,
    (Nat.le_floor_iff (exp_pos _).le).mp pFloor⟩

private theorem tail_word_nodup_sorted {length : ℝ} {word : List ℕ}
    (member : word ∈ ordinaryPhysicalDivisors length) :
    word.Nodup ∧ word.Pairwise (· ≥ ·) := by
  have sublist := (ordinaryPhysicalDivisors_iff_sublist length word).mp member
  exact ⟨(sort_nodup _ _).sublist sublist, (pairwise_sort _ _).sublist sublist⟩

private theorem tail_key_support {length : ℝ} {entry : ℕ × List ℕ}
    (word : entry.2 ∈ ordinaryPhysicalDivisors length)
    (mark : entry.1 = 1 ∨ entry.1.Prime ∧ exp ((3 / 32) * length) < (entry.1 : ℝ)) :
    (entry.1 * entry.2.prod).primeFactors = sprintTailTerminalFixedPrimes entry.1 entry.2 := by
  have markOutside : entry.1 ∉ entry.2 := by
    intro inside
    have prime := tail_word_prime_below word inside
    rcases mark with root | actual
    · exact prime.1.ne_one root
    · exact actual.2.not_ge prime.2
  have factorPrimes : ∀ p ∈ sprintTailTerminalFixedPrimes entry.1 entry.2, p.Prime := by
    intro p hp
    unfold sprintTailTerminalFixedPrimes at hp
    rcases mark with root | actual
    · rw [if_pos root] at hp
      exact (tail_word_prime_below word (List.mem_toFinset.mp hp)).1
    · rw [if_neg actual.1.ne_one] at hp
      rcases mem_insert.mp hp with equal | inWord
      · exact equal ▸ actual.1
      · exact (tail_word_prime_below word (List.mem_toFinset.mp inWord)).1
  rw [← sprintTailTerminal_fixedModulus (tail_word_nodup_sorted word).1 markOutside]
  exact Nat.primeFactors_prod factorPrimes

private theorem tail_larger_filter {length : ℝ} {entry : ℕ × List ℕ}
    (word : entry.2 ∈ ordinaryPhysicalDivisors length)
    (mark : entry.1 = 1 ∨ entry.1.Prime ∧ exp ((3 / 32) * length) < (entry.1 : ℝ)) :
    (sprintTailTerminalFixedPrimes entry.1 entry.2).filter
      (fun p : ℕ => exp ((3 / 32) * length) < (p : ℝ)) =
        if entry.1 = 1 then ∅ else {entry.1} := by
  unfold sprintTailTerminalFixedPrimes
  have excludesWord (p : ℕ) (hp : p ∈ entry.2.toFinset) :
      ¬exp ((3 / 32) * length) < (p : ℝ) :=
    not_lt_of_ge (tail_word_prime_below word (List.mem_toFinset.mp hp)).2
  rcases mark with root | actual
  · rw [if_pos root, if_pos root]
    exact filter_eq_empty_iff.mpr excludesWord
  · rw [if_neg actual.1.ne_one, if_neg actual.1.ne_one, filter_insert, if_pos actual.2,
      filter_eq_empty_iff.mpr excludesWord] <;> simp

private theorem tail_smaller_filter {length : ℝ} {entry : ℕ × List ℕ}
    (word : entry.2 ∈ ordinaryPhysicalDivisors length)
    (mark : entry.1 = 1 ∨ entry.1.Prime ∧ exp ((3 / 32) * length) < (entry.1 : ℝ)) :
    (sprintTailTerminalFixedPrimes entry.1 entry.2).filter
      (fun p : ℕ => (p : ℝ) ≤ exp ((3 / 32) * length)) = entry.2.toFinset := by
  unfold sprintTailTerminalFixedPrimes
  have full : (entry.2.toFinset.filter (fun p : ℕ => (p : ℝ) ≤ exp ((3 / 32) * length))) =
      entry.2.toFinset :=
    filter_eq_self.mpr (fun p hp => (tail_word_prime_below word (List.mem_toFinset.mp hp)).2)
  rcases mark with root | actual
  · rw [if_pos root, full]
  · rw [if_neg actual.1.ne_one, filter_insert, if_neg actual.2.not_ge, full]

set_option maxHeartbeats 900000 in
/-- The word is recovered from the small prime factors, and its exterior
mark, when present, is recovered as the unique prime above the sieve cutoff. -/
theorem sprintTailTerminal_product_injOn {length : ℝ} (entries : Finset (ℕ × List ℕ))
    (word : ∀ entry ∈ entries, entry.2 ∈ ordinaryPhysicalDivisors length)
    (mark : ∀ entry ∈ entries,
      entry.1 = 1 ∨ entry.1.Prime ∧ exp ((3 / 32) * length) < (entry.1 : ℝ)) :
    Set.InjOn (fun entry : ℕ × List ℕ => entry.1 * entry.2.prod) entries := by
  intro x xMem y yMem identical
  have factors := congrArg Nat.primeFactors identical
  change (x.1 * x.2.prod).primeFactors = (y.1 * y.2.prod).primeFactors at factors
  rw [tail_key_support (word x xMem) (mark x xMem), tail_key_support (word y yMem) (mark y yMem)] at factors
  have markFactors := congrArg (fun values : Finset ℕ =>
    values.filter (fun p : ℕ => exp ((3 / 32) * length) < (p : ℝ))) factors
  rw [tail_larger_filter (word x xMem) (mark x xMem), tail_larger_filter (word y yMem) (mark y yMem)] at markFactors
  have markEq : x.1 = y.1 := by
    by_cases hx : x.1 = 1 <;> by_cases hy : y.1 = 1 <;> simp_all
  have wordFactors := congrArg (fun values : Finset ℕ =>
    values.filter (fun p : ℕ => (p : ℝ) ≤ exp ((3 / 32) * length))) factors
  rw [tail_smaller_filter (word x xMem) (mark x xMem), tail_smaller_filter (word y yMem) (mark y yMem)] at wordFactors
  obtain ⟨xd, xs⟩ := tail_word_nodup_sorted (word x xMem)
  obtain ⟨yd, ys⟩ := tail_word_nodup_sorted (word y yMem)
  have wordEq := List.Perm.eq_of_pairwise (fun _ _ _ _ larger smaller => le_antisymm smaller larger) xs ys
    (List.perm_of_nodup_nodup_toFinset_eq xd yd wordFactors)
  exact Prod.ext markEq wordEq

/-- Count the jointly marked and unmarked raw words without multiplying by
the number of possible exterior primes. -/
theorem sprintTailTerminal_distinctProduct_card {length bound : ℝ} (entries : Finset (ℕ × List ℕ))
    (word : ∀ entry ∈ entries, entry.2 ∈ ordinaryPhysicalDivisors length)
    (mark : ∀ entry ∈ entries,
      entry.1 = 1 ∨ entry.1.Prime ∧ exp ((3 / 32) * length) < (entry.1 : ℝ))
    (nonnegative : 0 ≤ bound)
    (cutoff : ∀ entry ∈ entries, ((entry.1 * entry.2.prod : ℕ) : ℝ) ≤ bound) :
    (entries.card : ℝ) ≤ bound + 1 := by
  let key (entry : ℕ × List ℕ) := entry.1 * entry.2.prod
  have imageIn : entries.image key ⊆ range (⌊bound⌋₊ + 1) := by
    intro value present
    obtain ⟨entry, member, rfl⟩ := mem_image.mp present
    exact mem_range.mpr (Nat.lt_succ_iff.mpr (Nat.le_floor (cutoff entry member)))
  have count := card_le_card imageIn
  rw [card_image_of_injOn (sprintTailTerminal_product_injOn entries word mark), card_range] at count
  have countReal : (entries.card : ℝ) ≤ (⌊bound⌋₊ : ℝ) + 1 := by exact_mod_cast count
  exact countReal.trans (add_le_add_left (Nat.floor_le nonnegative) _)

#print axioms sprintTailTerminal_product_injOn
#print axioms sprintTailTerminal_distinctProduct_card

end

end UnifiedSievePilot
