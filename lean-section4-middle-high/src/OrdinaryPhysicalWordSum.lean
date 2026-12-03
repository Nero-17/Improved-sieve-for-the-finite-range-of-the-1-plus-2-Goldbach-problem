import OrdinaryWordExpansion
import OrdinaryStratifiedAverage
import OrdinaryPrefix

namespace UnifiedSievePilot

open Finset MeasureTheory Set
open scoped Classical

noncomputable section

private theorem rosserAcceptedWords_nodup {α : Type*} (passes : List α → α → Bool)
    {upper : Bool} {primes selected : List α} (distinct : primes.Nodup) :
    (rosserAcceptedWords passes upper primes selected).Nodup := by
  induction primes generalizing upper selected with
  | nil => simp [rosserAcceptedWords]
  | cons p ps ih =>
    obtain ⟨outside, tailDistinct⟩ := List.nodup_cons.mp distinct
    simp only [rosserAcceptedWords]
    split
    · apply List.nodup_append.mpr
      refine ⟨ih tailDistinct, (ih tailDistinct).map (fun a b equal => (List.cons.inj equal).2), ?_⟩
      intro first skipped second included equality
      subst second
      obtain ⟨word, _, rfl⟩ := List.mem_map.mp included
      exact outside ((rosserAcceptedWords_sublist passes skipped).subset (by simp))
    · simpa only [List.append_nil] using (ih (upper := upper) (selected := selected) tailDistinct)

theorem ordinaryPhysicalDivisors_iff_sublist (length : ℝ) (word : List ℕ) :
    let primes := ordinaryPrimePrefix ⌊Real.exp ((3 / 32 : ℝ) * length)⌋₊
    word ∈ ordinaryPhysicalDivisors length ↔ word.Sublist (primes.sort (· ≥ ·)) := by
  intro primes
  change word ∈ primes.powerset.image (fun selected => selected.sort (· ≥ ·)) ↔ _
  constructor
  · intro member
    obtain ⟨subset, contained, rfl⟩ := mem_image.mp member
    have included := mem_powerset.mp contained
    have inclusion : subset.sort (· ≥ ·) ⊆ primes.sort (· ≥ ·) := by
      intro p member
      exact (mem_sort _).mpr (included ((mem_sort _).mp member))
    exact List.sublist_of_subperm_of_pairwise
      (List.subperm_of_subset (Finset.sort_nodup _ _) inclusion)
      (Finset.pairwise_sort _ _) (Finset.pairwise_sort _ _)
  · intro sublist
    have included : word.toFinset ⊆ primes := fun p member =>
      (mem_sort _).mp (sublist.subset (List.mem_toFinset.mp member))
    have distinct := (Finset.sort_nodup primes (· ≥ ·)).sublist sublist
    have sorted := (Finset.pairwise_sort primes (· ≥ ·)).sublist sublist
    have recovered : word.toFinset.sort (· ≥ ·) = word := by
      apply List.Perm.eq_of_pairwise (fun _ _ _ _ larger smaller => le_antisymm smaller larger)
        (Finset.pairwise_sort _ _) sorted
      apply List.perm_of_nodup_nodup_toFinset_eq (Finset.sort_nodup _ _) distinct
      simp
    exact mem_image.mpr ⟨word.toFinset, mem_powerset.mpr included, recovered⟩

private theorem signedWordMass_sign (density : ℕ → ℝ) (word : List ℕ) :
    signedWordMass density word =
      if word.length % 2 = 0 then (word.map density).prod else -(word.map density).prod := by
  induction word with
  | nil => simp [signedWordMass]
  | cons p ps ih =>
    have consMass : signedWordMass density (p :: ps) =
        (-density p) * signedWordMass density ps := rfl
    have parity : (ps.length + 1) % 2 = 0 ↔ ¬ ps.length % 2 = 0 := by omega
    rw [consMass, ih]
    simp only [List.length_cons, List.map_cons, List.prod_cons, parity]
    by_cases even : ps.length % 2 = 0 <;> simp [even, neg_mul]

private def rosserParityMass (parity : OrdinaryParity) (masses : ℝ × ℝ) : ℝ :=
  match parity with
  | .lower => masses.2
  | .upper => masses.1

/-- The exact recursion used on physical integers is the signed finite sum
used by the directed certificate. The statement applies to any local density. -/
theorem ordinaryRosserMass_eq_physicalWordSum (parity : OrdinaryParity) {length level : ℝ}
    (positive : 0 < length) (sample : ℕ → ℝ) (density : ℕ → ℝ) :
    let primes := ordinaryPrimePrefix ⌊Real.exp ((3 / 32 : ℝ) * length)⌋₊
    let label := ordinaryPhysicalLabel length sample
    let masses := rosserMass density (actualLabelPass label level) (primes.sort (· ≥ ·)) []
    (match parity with
      | .lower => masses.2
      | .upper => masses.1) =
      ordinaryRosserSum (ordinaryPhysicalDivisors length) (fun word => (word.map density).prod)
        (ordinaryRosserPasses parity (fun p => label p / length) (level / length)) := by
  intro primes label masses
  let upper := match parity with
    | .lower => false
    | .upper => true
  let words := rosserAcceptedWords (actualLabelPass label level) upper (primes.sort (· ≥ ·)) []
  have exactWords :
      words.toFinset =
        (ordinaryPhysicalDivisors length).filter
          (ordinaryRosserPasses parity (fun p => label p / length) (level / length)) := by
    ext word
    rw [List.mem_toFinset, mem_filter]
    change word ∈ rosserAcceptedWords (actualLabelPass label level) upper (primes.sort (· ≥ ·)) [] ↔ _
    rw [mem_rosserAcceptedWords]
    have wordTest :
        rosserWordPasses (actualLabelPass label level) upper [] word ↔
          ordinaryRosserPasses parity label level word := by
      cases parity
      · exact rosserWordPasses_at_root .lower label level word
      · exact rosserWordPasses_at_root .upper label level word
    exact and_congr (ordinaryPhysicalDivisors_iff_sublist length word).symm
      (wordTest.trans (ordinaryRosserPasses_normalized_iff parity label level length positive word).symm)
  have distinct : words.Nodup := rosserAcceptedWords_nodup _ (Finset.sort_nodup _ _)
  have fromRecursion : rosserParityMass parity masses = (words.map (signedWordMass density)).sum := by
    have identity := rosserMass_eq_wordSums density (actualLabelPass label level) (primes.sort (· ≥ ·)) []
    cases parity
    · exact identity.2
    · exact identity.1
  change rosserParityMass parity masses = _
  rw [fromRecursion, ← List.sum_toFinset _ distinct, exactWords, sum_filter]
  unfold ordinaryRosserSum
  apply sum_congr rfl
  intro word _
  rw [signedWordMass_sign]

#print axioms ordinaryRosserMass_eq_physicalWordSum

end

end UnifiedSievePilot
