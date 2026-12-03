import SprintTailDistributionLastCharge
import SprintTailDistributionLabel
import SprintTailDistributionPhysicalSupport

namespace UnifiedSievePilot

open Finset Real ChenSections
open scoped Classical

/-- Last tested letter bounds for the actual sampled Rosser blocks. The
first inequality retains the dependence on the draw at the last prime. -/
theorem tailRosserPhysicalBlock_actualCutoffs [GeneralizedRiemannHypothesis]
    {N mark : ℕ} (tail : 280 ≤ log (N : ℝ)) (markPositive : 0 < mark)
    (parity : OrdinaryParity) (sample : ℕ → ℝ)
    (unit : ∀ p, 0 ≤ sample p ∧ sample p ≤ 1) {block : List ℕ × List ℕ}
    (member : block ∈ tailRosserTerminalBlocks
      (actualLabelPass (ordinaryPhysicalLabel (log (N : ℝ)) sample)
        (ordinaryMarkedLevel (log (N : ℝ)) mark))
      (match parity with | .lower => false | .upper => true)
      ((ordinaryPrimePrefix ⌊exp ((3 / 32) * log (N : ℝ))⌋₊).sort (· ≥ ·)) []) :
    ∃ earlier last, block.1 = earlier ++ [last] ∧
      last ∈ ordinaryPrimePrefix ⌊exp ((3 / 32) * log (N : ℝ))⌋₊ ∧
      (mark : ℝ) * (earlier.map (fun p : ℕ => (p : ℝ))).prod <
        exp (((19 / 40) / 0.9986) * log (N : ℝ) -
          (3 * 0.7397 / (0.9987 * ordinaryPrimeVolumeBefore (last : ℝ))) /
            (1 - sample last / ((last : ℝ) - 1))) ∧
      (13 ≤ last → (mark : ℝ) * (earlier.map (fun p : ℕ => (p : ℝ))).prod * (last : ℝ) ^ 3 <
        exp (((19 / 40) / 0.9986) * log (N : ℝ))) := by
  have cutoff : ∃ earlier last, block.1 = earlier ++ [last] ∧
      (mark : ℝ) * (earlier.map (fun p : ℕ => (p : ℝ))).prod <
        exp (((19 / 40) * log (N : ℝ) - 3 * ordinaryPhysicalLabel (log (N : ℝ)) sample last) / 0.9986) := by
    have labels (p : ℕ) (present : p ∈ ordinaryPrimePrefix ⌊exp ((3 / 32) * log (N : ℝ))⌋₊)
        (lower : 13 ≤ p) := tail_actual_log_label_ge tail (mem_filter.mp present).2.2 lower sample
          (unit p).1 (unit p).2
    cases parity
    · exact tailRosserPhysicalBlock_multiplicativeCutoff (by norm_num) (by norm_num)
        markPositive .lower sample labels member
    · exact tailRosserPhysicalBlock_multiplicativeCutoff (by norm_num) (by norm_num)
        markPositive .upper sample labels member
  obtain ⟨earlier, last, split, upper⟩ := cutoff
  obtain ⟨_, sublist, _, _⟩ := tail_rosserBlock_terminal_support _ member
  have lastMember : last ∈ ordinaryPrimePrefix ⌊exp ((3 / 32) * log (N : ℝ))⌋₊ := by
    apply (mem_sort (fun (a b : ℕ) => a ≥ b)).mp
    apply sublist.subset
    apply List.mem_append_left _
    rw [split]
    simp
  obtain ⟨lastAbove, lastPrime⟩ := (mem_filter.mp lastMember).2
  have volumeCharge := tail_actualLastPrime_charge tail (show 2 < last by omega) sample (unit last).2
  refine ⟨earlier, last, split, lastMember, upper.trans_le (exp_le_exp.mpr ?_), ?_⟩
  · convert sub_le_sub_left volumeCharge (((19 / 40) / 0.9986) * log (N : ℝ)) using 1 <;> ring
  intro lastLower
  have logarithmicCharge := mul_le_mul_of_nonneg_left
    (tail_actual_log_label_ge tail lastPrime lastLower sample (unit last).1 (unit last).2)
    (show (0 : ℝ) ≤ 3 / 0.9986 by norm_num)
  have improved := upper.trans_le (exp_le_exp.mpr (show
      ((19 / 40) * log (N : ℝ) - 3 * ordinaryPhysicalLabel (log (N : ℝ)) sample last) / 0.9986 ≤
      ((19 / 40) / 0.9986) * log (N : ℝ) - 3 * log (last : ℝ) by
    convert sub_le_sub_left logarithmicCharge (((19 / 40) / 0.9986) * log (N : ℝ)) using 1 <;> ring))
  have lastPositive : (0 : ℝ) < last := Nat.cast_pos.mpr lastPrime.pos
  have cube : exp (3 * log (last : ℝ)) = (last : ℝ) ^ 3 := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, exp_nat_mul, exp_log lastPositive]
  rw [exp_sub, cube] at improved
  exact (lt_div_iff₀ (pow_pos lastPositive _)).mp improved

#print axioms tailRosserPhysicalBlock_actualCutoffs

/-- The first tested prime of a nontrivial marked upper block supplies the
separate cubic gate used to count marked triples. -/
theorem tailRosserPhysicalBlock_markedFirstCubic [GeneralizedRiemannHypothesis]
    {N mark first : ℕ} (tail : 280 ≤ log (N : ℝ)) (markPositive : 0 < mark)
    (firstLower : 13 ≤ first) (sample : ℕ → ℝ)
    (unit : ∀ p, 0 ≤ sample p ∧ sample p ≤ 1) {block : List ℕ × List ℕ} {rest : List ℕ}
    (split : block.1 = first :: rest)
    (member : block ∈ tailRosserTerminalBlocks
      (actualLabelPass (ordinaryPhysicalLabel (log (N : ℝ)) sample)
        (ordinaryMarkedLevel (log (N : ℝ)) mark)) true
      ((ordinaryPrimePrefix ⌊exp ((3 / 32) * log (N : ℝ))⌋₊).sort (· ≥ ·)) []) :
    (mark : ℝ) * (first : ℝ) ^ 3 < exp (((19 / 40) / 0.9986) * log (N : ℝ)) := by
  obtain ⟨_, sublist, passes, _⟩ := tail_rosserBlock_terminal_support _ member
  have firstMember : first ∈ ordinaryPrimePrefix ⌊exp ((3 / 32) * log (N : ℝ))⌋₊ := by
    apply (mem_sort (fun (a b : ℕ) => a ≥ b)).mp
    apply sublist.subset
    apply List.mem_append_left _
    simp [split]
  have firstPrime := (mem_filter.mp firstMember).2.2
  have gates := (rosserWordPasses_at_root .upper (ordinaryPhysicalLabel (log (N : ℝ)) sample)
    (ordinaryMarkedLevel (log (N : ℝ)) mark) block.1).mp passes
  have gate : 3 * ordinaryPhysicalLabel (log (N : ℝ)) sample first <
      (19 / 40) * log (N : ℝ) - log (mark : ℝ) := by
    rw [split] at gates
    exact (by simpa [ordinaryRosserPasses, ordinaryMarkedLevel, ordinaryUnmarkedLevel,
      ordinaryRosserPassesFrom, OrdinaryParity.tested] using gates.1 (by norm_num [OrdinaryParity.tested]))
  have firstPrice := tail_actual_log_label_ge tail firstPrime firstLower sample (unit first).1 (unit first).2
  have realMarkPositive : (0 : ℝ) < mark := Nat.cast_pos.mpr markPositive
  have logMark := log_nonneg (show (1 : ℝ) ≤ mark by exact_mod_cast markPositive)
  have logBound : log (mark : ℝ) + 3 * log (first : ℝ) < ((19 / 40) / 0.9986) * log (N : ℝ) := by
    linarith only [gate, firstPrice, logMark]
  have expBound := exp_lt_exp.mpr logBound
  have firstPositive : (0 : ℝ) < first := Nat.cast_pos.mpr firstPrime.pos
  have cube : exp (3 * log (first : ℝ)) = (first : ℝ) ^ 3 := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, exp_nat_mul, exp_log firstPositive]
  rw [exp_add, exp_log realMarkPositive, cube] at expBound
  exact expBound

#print axioms tailRosserPhysicalBlock_markedFirstCubic

end UnifiedSievePilot
