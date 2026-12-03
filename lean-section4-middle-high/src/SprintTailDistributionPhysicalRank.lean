import SprintTailDistributionPhysicalEntries
import SprintTailDistributionActualCutoff

namespace UnifiedSievePilot

open Finset Real ChenSections
open scoped Classical

/-- The only sieving primes preceding the last tested one are the larger
primes inside the physical sieve cutoff. -/
noncomputable def tailDistributionPredecessors (length : ℝ) (last : ℕ) : Finset ℕ :=
  (ordinaryPrimePrefix ⌊exp ((3 / 32) * length)⌋₊).filter (fun p => last < p)

private theorem tail_reduce_real_word_product (word : List ℕ) :
    (word.map (fun p : ℕ => (p : ℝ))).prod = (word.prod : ℕ) := by
  induction word with
  | nil => simp
  | cons p rest ih => simp only [List.map_cons, List.prod_cons, Nat.cast_mul, ih]

set_option maxHeartbeats 800000 in
/-- A true terminal entry carries an actual sorted predecessor word, the
tested cutoff from the physical draw, and the correct root or marked parity. -/
theorem tail_distribution_physical_rank_support [GeneralizedRiemannHypothesis]
    {N mark : ℕ} (tail : 280 ≤ log (N : ℝ)) (positiveMark : 0 < mark)
    (sample : ℕ → ℝ) (unit : ∀ p, 0 ≤ sample p ∧ sample p ≤ 1)
    {block : List ℕ × List ℕ} (member : block ∈ tailDistributionPhysicalBlockList N mark sample) :
    ∃ last ∈ ordinaryPrimePrefix ⌊exp ((3 / 32) * log (N : ℝ))⌋₊, ∃ earlier,
      block.1 = earlier ++ [last] ∧ earlier = block.1.dropLast ∧
      earlier ∈ ordinaryPhysicalDivisors (log (N : ℝ)) ∧
      earlier.toFinset ⊆ tailDistributionPredecessors (log (N : ℝ)) last ∧
      (if mark = 1 then earlier.length % 2 = 1 else earlier.length % 2 = 0) ∧
      ((mark * earlier.prod : ℕ) : ℝ) <
        exp (((19 / 40) / 0.9986) * log (N : ℝ) -
          (3 * 0.7397 / (0.9987 * ordinaryPrimeVolumeBefore (last : ℝ))) /
            (1 - sample last / ((last : ℝ) - 1))) ∧
      (13 ≤ last → ((mark * earlier.prod : ℕ) : ℝ) * (last : ℝ) ^ 3 <
        exp (((19 / 40) / 0.9986) * log (N : ℝ))) := by
  let coords := ordinaryPrimePrefix ⌊exp ((3 / 32) * log (N : ℝ))⌋₊
  let words := coords.sort (· ≥ ·)
  let passes := actualLabelPass (ordinaryPhysicalLabel (log (N : ℝ)) sample)
    (ordinaryMarkedLevel (log (N : ℝ)) mark)
  have raw : block ∈ tailRosserTerminalBlocks passes (if mark = 1 then false else true) words [] := member
  obtain ⟨_, combined, _, lengthParity⟩ := tail_rosserBlock_terminal_support _ raw
  have cutoff : ∃ earlier last, block.1 = earlier ++ [last] ∧ last ∈ coords ∧
      (mark : ℝ) * (earlier.map (fun p : ℕ => (p : ℝ))).prod <
        exp (((19 / 40) / 0.9986) * log (N : ℝ) -
          (3 * 0.7397 / (0.9987 * ordinaryPrimeVolumeBefore (last : ℝ))) /
            (1 - sample last / ((last : ℝ) - 1))) ∧
      (13 ≤ last → (mark : ℝ) * (earlier.map (fun p : ℕ => (p : ℝ))).prod * (last : ℝ) ^ 3 <
        exp (((19 / 40) / 0.9986) * log (N : ℝ))) := by
    by_cases root : mark = 1
    · rw [if_pos root] at raw
      exact tailRosserPhysicalBlock_actualCutoffs tail positiveMark .lower sample unit raw
    · rw [if_neg root] at raw
      exact tailRosserPhysicalBlock_actualCutoffs tail positiveMark .upper sample unit raw
  obtain ⟨earlier, last, split, lastMember, charged, cubic⟩ := cutoff
  have wordSublist : block.1.Sublist words := (List.sublist_append_left _ _).trans combined
  rw [split] at wordSublist lengthParity
  have earlierSublist : earlier.Sublist words := (List.sublist_append_left _ _).trans wordSublist
  have wordOrder := (pairwise_sort coords (· ≥ ·)).sublist wordSublist
  have wordNodup := (sort_nodup coords (· ≥ ·)).sublist wordSublist
  have subset : earlier.toFinset ⊆ tailDistributionPredecessors (log (N : ℝ)) last := by
    intro p member
    have inside := List.mem_toFinset.mp member
    have present : p ∈ coords := (mem_sort (fun (a b : ℕ) => a ≥ b)).mp (earlierSublist.subset inside)
    have larger := (List.pairwise_append.mp wordOrder).2.2 p inside last (by simp)
    have different := (List.nodup_append.mp wordNodup).2.2 p inside last (by simp)
    exact mem_filter.mpr ⟨present, lt_of_le_of_ne larger (Ne.symm different)⟩
  refine ⟨last, lastMember, earlier, split, ?_, (ordinaryPhysicalDivisors_iff_sublist _ _).mpr earlierSublist,
    subset, ?_, ?_, ?_⟩
  · simp [split, List.dropLast_append_cons]
  · by_cases root : mark = 1
    · simp only [if_pos root, List.length_append, List.length_cons, List.length_nil, zero_add,
        Bool.false_eq_true, ↓reduceIte] at lengthParity ⊢
      omega
    · simp only [if_neg root, List.length_append, List.length_cons, List.length_nil, zero_add, ↓reduceIte]
        at lengthParity ⊢
      omega
  · rw [Nat.cast_mul, ← tail_reduce_real_word_product]
    exact charged
  · intro large
    rw [Nat.cast_mul, ← tail_reduce_real_word_product]
    exact cubic large

#print axioms tail_distribution_physical_rank_support

end UnifiedSievePilot
