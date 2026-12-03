import SprintTailDistributionBlockSupport
import SprintTailDistributionSupport
import OrdinaryPrefix

namespace UnifiedSievePilot

open Finset Real
open scoped Classical

private theorem tail_actual_last_split (word : List ℕ) (nonempty : word ≠ []) :
    ∃ earlier last, word = earlier ++ [last] := by
  induction word with
  | nil => exact (nonempty rfl).elim
  | cons p ps ih =>
    by_cases empty : ps = []
    · exact ⟨[], p, by simp [empty]⟩
    · obtain ⟨earlier, last, split⟩ := ih empty
      exact ⟨p :: earlier, last, by simp only [split, List.cons_append]⟩

private theorem tail_rosser_gate_add_exterior (parity : OrdinaryParity) (label : ℕ → ℝ)
    (level exterior : ℝ) (word : List ℕ) (position : ℕ) (consumed : ℝ) :
    ordinaryRosserPassesFrom parity label (level - exterior) position consumed word ↔
      ordinaryRosserPassesFrom parity label level position (consumed + exterior) word := by
  induction word generalizing position consumed with
  | nil => simp [ordinaryRosserPassesFrom]
  | cons p ps ih =>
    simp only [ordinaryRosserPassesFrom]
    rw [show consumed + exterior + label p = consumed + label p + exterior by ring, ← ih]
    refine and_congr (forall_congr' fun _ => ?_) Iff.rfl
    constructor <;> intro h <;> linarith only [h]

/-- Actual tested cutoff for every terminal block of the physical lower or
marked upper progression, including the exterior marked prime in the product. -/
theorem tailRosserPhysicalBlock_multiplicativeCutoff {length scale : ℝ} {mark : ℕ}
    (scalePositive : 0 < scale) (scaleUpper : scale ≤ 1) (markPositive : 0 < mark)
    (parity : OrdinaryParity) (sample : ℕ → ℝ)
    (labels : ∀ p ∈ ordinaryPrimePrefix ⌊exp ((3 / 32) * length)⌋₊, 13 ≤ p →
      scale * log (p : ℝ) ≤ ordinaryPhysicalLabel length sample p)
    {block : List ℕ × List ℕ}
    (member : block ∈ tailRosserTerminalBlocks
      (actualLabelPass (ordinaryPhysicalLabel length sample) (ordinaryMarkedLevel length mark))
      (match parity with | .lower => false | .upper => true)
      ((ordinaryPrimePrefix ⌊exp ((3 / 32) * length)⌋₊).sort (· ≥ ·)) []) :
    ∃ earlier last, block.1 = earlier ++ [last] ∧
      (mark : ℝ) * (earlier.map (fun p : ℕ => (p : ℝ))).prod <
        exp (((19 / 40) * length - 3 * ordinaryPhysicalLabel length sample last) / scale) := by
  obtain ⟨nonempty, sublist, wordPasses, blockParity⟩ := tail_rosserBlock_terminal_support _ member
  obtain ⟨earlier, last, split⟩ := tail_actual_last_split block.1 nonempty
  have gates : ordinaryRosserPasses parity (ordinaryPhysicalLabel length sample)
      (ordinaryMarkedLevel length mark) block.1 := by
    apply (rosserWordPasses_at_root parity (ordinaryPhysicalLabel length sample)
      (ordinaryMarkedLevel length mark) block.1).mp
    cases parity <;> exact wordPasses
  rw [split] at gates blockParity
  have finalTest : parity.tested (1 + earlier.length) := by
    cases parity <;> simp only [OrdinaryParity.tested, List.length_append, List.length_cons,
      List.length_nil, zero_add, Bool.false_eq_true, ↓reduceIte] at blockParity ⊢ <;> omega
  have positivity : (0 : ℝ) < mark := Nat.cast_pos.mpr markPositive
  have markLog : 0 ≤ log (mark : ℝ) := log_nonneg (by exact_mod_cast markPositive)
  have earlierMember (p : ℕ) (present : p ∈ earlier) :
      p ∈ ordinaryPrimePrefix ⌊exp ((3 / 32) * length)⌋₊ := by
    apply (mem_sort (fun (a b : ℕ) => a ≥ b)).mp
    apply sublist.subset
    apply List.mem_append_left _
    rw [split]
    exact List.mem_append_left _ present
  have lastMember : last ∈ ordinaryPrimePrefix ⌊exp ((3 / 32) * length)⌋₊ := by
    apply (mem_sort (fun (a b : ℕ) => a ≥ b)).mp
    apply sublist.subset
    apply List.mem_append_left _
    rw [split]
    simp
  have lastPrime : last.Prime := (mem_filter.mp lastMember).2.2
  have lastAbove : 7 < last := (mem_filter.mp lastMember).2.1
  have lastLower : 11 ≤ last := by
    by_contra small
    interval_cases last <;> norm_num at lastPrime
  have coreSublist : block.1.Sublist
      ((ordinaryPrimePrefix ⌊exp ((3 / 32) * length)⌋₊).sort (· ≥ ·)) :=
    (List.sublist_append_left _ _).trans sublist
  have ordered := (Finset.pairwise_sort _ (· ≥ ·)).sublist coreSublist
  have distinct := (Finset.sort_nodup _ (· ≥ ·)).sublist coreSublist
  rw [split] at ordered distinct
  have earlierLower (p : ℕ) (present : p ∈ earlier) : 13 ≤ p := by
    have after := (List.pairwise_append.mp ordered).2.2 p present last (by simp)
    have different := (List.nodup_append.mp distinct).2.2 p present last (by simp)
    have pPrime : p.Prime := (mem_filter.mp (earlierMember p present)).2.2
    have pNotTwelve : p ≠ 12 := by rintro rfl; norm_num at pPrime
    omega
  have logMark : scale * log (mark : ℝ) ≤ 0 + log (mark : ℝ) := by
    simpa using mul_le_of_le_one_left markLog scaleUpper
  have translated := (tail_rosser_gate_add_exterior parity (ordinaryPhysicalLabel length sample)
    ((19 / 40) * length) (log (mark : ℝ)) (earlier ++ [last]) 1 0).mp gates
  refine ⟨earlier, last, split, ?_⟩
  exact tail_rosser_tested_prefix_product_lt parity (ordinaryPhysicalLabel length sample)
    scalePositive positivity logMark (fun p hp => by
      have bound := earlierLower p hp
      omega) (fun p hp => labels p (earlierMember p hp) (earlierLower p hp)) translated finalTest

#print axioms tailRosserPhysicalBlock_multiplicativeCutoff

end UnifiedSievePilot
