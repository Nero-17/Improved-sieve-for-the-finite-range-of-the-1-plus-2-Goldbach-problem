import SprintTailDistributionPhysicalSupport
import SprintCentralOrdinaryLabelVolume

namespace UnifiedSievePilot

open Finset Real

noncomputable section

/-- The initial central Rosser blocks satisfy the quantitative
last-tested-prime cutoff of the manuscript, for every physical draw.
The normalized exterior mark is included in the retained prefix. -/
theorem centralOrdinary_initialBlock_cutoff {length : ℝ} {mark : ℕ}
    (lower : 90 ≤ length) (upper : length ≤ 108) (markPositive : 0 < mark)
    (parity : OrdinaryParity) (sample : ℕ → ℝ)
    (draw : ∀ p, 0 ≤ sample p ∧ sample p ≤ 1)
    {block : List ℕ × List ℕ}
    (member : block ∈ tailRosserTerminalBlocks
      (actualLabelPass (ordinaryPhysicalLabel length sample) (ordinaryMarkedLevel length mark))
      (match parity with | .lower => false | .upper => true)
      ((ordinaryPrimePrefix ⌊exp ((3 / 32) * length)⌋₊).sort (· ≥ ·)) []) :
    ∃ (before : List ℕ) (last : ℕ), block.1 = before ++ [last] ∧
      (mark : ℝ) * (before.map (fun p : ℕ => (p : ℝ))).prod /
        exp (((19 / 40) / 0.9963) * length) ≤
        exp (-(3 * 0.7397 /
          (0.9987 * ordinaryPrimeVolumeBefore (last : ℝ) * (1 - sample last / ((last : ℝ) - 1))))) := by
  have labels (p : ℕ) (belongs : p ∈ ordinaryPrimePrefix ⌊exp ((3 / 32) * length)⌋₊)
      (large : 13 ≤ p) : (0.9963 : ℝ) * log (p : ℝ) ≤ ordinaryPhysicalLabel length sample p := by
    apply centralOrdinaryLabel_initial lower upper sample large _ (draw p).1 (draw p).2
    exact (Nat.le_floor_iff (exp_pos _).le).1
      (Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp belongs).1))
  have support : ∃ (before : List ℕ) (last : ℕ), block.1 = before ++ [last] ∧
      (mark : ℝ) * (before.map (fun p : ℕ => (p : ℝ))).prod <
        exp (((19 / 40) * length - 3 * ordinaryPhysicalLabel length sample last) / 0.9963) := by
    cases parity
    · exact tailRosserPhysicalBlock_multiplicativeCutoff (by norm_num : (0 : ℝ) < 0.9963)
        (by norm_num) markPositive .lower sample labels member
    · exact tailRosserPhysicalBlock_multiplicativeCutoff (by norm_num : (0 : ℝ) < 0.9963)
        (by norm_num) markPositive .upper sample labels member
  obtain ⟨before, last, split, cutoff⟩ := support
  refine ⟨before, last, split, ?_⟩
  have blockSublist := (tail_rosserBlock_terminal_support _ member).2.1
  have lastMember : last ∈ ordinaryPrimePrefix ⌊exp ((3 / 32) * length)⌋₊ := by
    apply (Finset.mem_sort (fun (a b : ℕ) => a ≥ b)).mp
    apply blockSublist.subset
    apply List.mem_append_left _
    simp [split]
  have lastLarge : (7 : ℝ) < last := by exact_mod_cast (mem_filter.mp lastMember).2.1
  have survival : 0 < 1 - sample last / ((last : ℝ) - 1) := by
    apply sub_pos.mpr ((div_lt_one (by linarith only [lastLarge])).mpr _)
    linarith only [(draw last).2, lastLarge]
  let denominator := ordinaryPrimeVolumeBefore (last : ℝ) * (1 - sample last / ((last : ℝ) - 1))
  have positive : 0 < denominator := mul_pos (ordinaryPrimeVolumeBefore_pos _) survival
  obtain ⟨cutoffLower, cutoffUpper⟩ := centralOrdinaryLabel_cutoff_bounds lower upper
  have volume := centralOrdinaryLabel_volume cutoffLower (cutoffUpper.trans (by norm_num))
  rw [log_exp] at volume
  have strong : (0.7397 : ℝ) / denominator ≤ ordinaryPhysicalLabel length sample last := by
    unfold ordinaryPhysicalLabel
    exact div_le_div_of_nonneg_right (by linarith only [volume]) positive.le
  apply (div_le_iff₀ (exp_pos _)).mpr
  rw [← exp_add]
  refine cutoff.le.trans (exp_le_exp.mpr ?_)
  have price : (3 * 0.7397 : ℝ) / (0.9987 * denominator) ≤
      3 * ordinaryPhysicalLabel length sample last / 0.9963 := by
    calc
      _ ≤ (3 * 0.7397 : ℝ) / (0.9963 * denominator) :=
        div_le_div_of_nonneg_left (by norm_num) (mul_pos (by norm_num) positive)
          (mul_le_mul_of_nonneg_right (by norm_num) positive.le)
      _ = 3 * (0.7397 / denominator) / 0.9963 := by
        field_simp [positive.ne']
        <;> ring
      _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left strong (by norm_num)) (by norm_num)
  rw [show (0.9987 : ℝ) * ordinaryPrimeVolumeBefore (last : ℝ) *
      (1 - sample last / ((last : ℝ) - 1)) = 0.9987 * denominator by unfold denominator; ring]
  rw [sub_div, show (19 / 40 : ℝ) / 0.9963 * length = ((19 / 40) * length) / 0.9963 by ring]
  linarith only [price]

#print axioms centralOrdinary_initialBlock_cutoff

end
end UnifiedSievePilot
