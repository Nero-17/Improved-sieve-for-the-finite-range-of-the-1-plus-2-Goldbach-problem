import SprintTailDistributionPhysicalSupport
import SprintCentralOrdinaryLateLabel

namespace UnifiedSievePilot

open Finset Real ChenSections

noncomputable section

/-- The later central Rosser blocks satisfy the quantitative
last-tested-prime cutoff of the manuscript, for every physical draw.
The normalized exterior mark is included in the retained prefix. -/
theorem centralOrdinary_lateBlock_cutoff [GeneralizedRiemannHypothesis] {N mark : ℕ}
    (lower : 108 ≤ log (N : ℝ)) (markPositive : 0 < mark)
    (parity : OrdinaryParity) (sample : ℕ → ℝ)
    (draw : ∀ p, 0 ≤ sample p ∧ sample p ≤ 1)
    {block : List ℕ × List ℕ} :
    let length := log (N : ℝ)
    block ∈ tailRosserTerminalBlocks
      (actualLabelPass (ordinaryPhysicalLabel length sample) (ordinaryMarkedLevel length mark))
      (match parity with | .lower => false | .upper => true)
      ((ordinaryPrimePrefix ⌊exp ((3 / 32) * length)⌋₊).sort (· ≥ ·)) [] →
    ∃ (before : List ℕ) (last : ℕ), block.1 = before ++ [last] ∧
      (mark : ℝ) * (before.map (fun p : ℕ => (p : ℝ))).prod /
        exp (((19 / 40) / 0.998529) * length) ≤
        exp (-(3 * 0.7397 /
          (0.9987 * ordinaryPrimeVolumeBefore (last : ℝ) * (1 - sample last / ((last : ℝ) - 1))))) := by
  intro length member
  have labels (p : ℕ) (belongs : p ∈ ordinaryPrimePrefix ⌊exp ((3 / 32) * length)⌋₊)
      (large : 13 ≤ p) : (0.998529 : ℝ) * log (p : ℝ) ≤ ordinaryPhysicalLabel length sample p := by
    apply centralOrdinaryLabel_late lower large _ sample (draw p).1 (draw p).2
    exact (Nat.le_floor_iff (exp_pos _).le).1
      (Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp belongs).1))
  have support : ∃ (before : List ℕ) (last : ℕ), block.1 = before ++ [last] ∧
      (mark : ℝ) * (before.map (fun p : ℕ => (p : ℝ))).prod <
        exp (((19 / 40) * length - 3 * ordinaryPhysicalLabel length sample last) / 0.998529) := by
    cases parity
    · exact tailRosserPhysicalBlock_multiplicativeCutoff (by norm_num : (0 : ℝ) < 0.998529)
        (by norm_num) markPositive .lower sample labels member
    · exact tailRosserPhysicalBlock_multiplicativeCutoff (by norm_num : (0 : ℝ) < 0.998529)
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
  have volume := centralOrdinary_markedVolume_ge_7403 lower
  change (0.7403 : ℝ) / ((3 / 32) * length) ≤
    ordinaryPrimeVolumeBefore (exp ((3 / 32) * length)) at volume
  have basePositive : (0 : ℝ) < (3 / 32) * length := by
    dsimp only [length]
    linarith only [lower]
  have scaledVolume := (div_le_iff₀ basePositive).mp volume
  have strong : (0.7397 : ℝ) / denominator ≤ ordinaryPhysicalLabel length sample last := by
    unfold ordinaryPhysicalLabel
    exact div_le_div_of_nonneg_right (by nlinarith only [scaledVolume]) positive.le
  apply (div_le_iff₀ (exp_pos _)).mpr
  rw [← exp_add]
  refine cutoff.le.trans (exp_le_exp.mpr ?_)
  have price : (3 * 0.7397 : ℝ) / (0.9987 * denominator) ≤
      3 * ordinaryPhysicalLabel length sample last / 0.998529 := by
    calc
      _ ≤ (3 * 0.7397 : ℝ) / (0.998529 * denominator) :=
        div_le_div_of_nonneg_left (by norm_num) (mul_pos (by norm_num) positive)
          (mul_le_mul_of_nonneg_right (by norm_num) positive.le)
      _ = 3 * (0.7397 / denominator) / 0.998529 := by
        field_simp [positive.ne']
        <;> ring
      _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left strong (by norm_num)) (by norm_num)
  rw [show (0.9987 : ℝ) * ordinaryPrimeVolumeBefore (last : ℝ) *
      (1 - sample last / ((last : ℝ) - 1)) = 0.9987 * denominator by unfold denominator; ring]
  rw [sub_div, show (19 / 40 : ℝ) / 0.998529 * length = ((19 / 40) * length) / 0.998529 by ring]
  linarith only [price]

/-- The same actual support above the last-prime finite range uses the
natural cubic cutoff, with the retained exterior mark included. -/
theorem centralOrdinary_lateBlock_cubic_cutoff [GeneralizedRiemannHypothesis] {N mark : ℕ}
    (lower : 108 ≤ log (N : ℝ)) (markPositive : 0 < mark)
    (parity : OrdinaryParity) (sample : ℕ → ℝ)
    (draw : ∀ p, 0 ≤ sample p ∧ sample p ≤ 1)
    {block : List ℕ × List ℕ} :
    let length := log (N : ℝ)
    block ∈ tailRosserTerminalBlocks
      (actualLabelPass (ordinaryPhysicalLabel length sample) (ordinaryMarkedLevel length mark))
      (match parity with | .lower => false | .upper => true)
      ((ordinaryPrimePrefix ⌊exp ((3 / 32) * length)⌋₊).sort (· ≥ ·)) [] →
    ∃ (before : List ℕ) (last : ℕ), block.1 = before ++ [last] ∧
      (13 ≤ last → (mark : ℝ) * (before.map (fun p : ℕ => (p : ℝ))).prod ≤
        exp (((19 / 40) / 0.998529) * length) / (last : ℝ)^3) := by
  intro length member
  have labels (p : ℕ) (belongs : p ∈ ordinaryPrimePrefix ⌊exp ((3 / 32) * length)⌋₊)
      (large : 13 ≤ p) : (0.998529 : ℝ) * log (p : ℝ) ≤ ordinaryPhysicalLabel length sample p := by
    apply centralOrdinaryLabel_late lower large _ sample (draw p).1 (draw p).2
    exact (Nat.le_floor_iff (exp_pos _).le).1
      (Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp belongs).1))
  have support : ∃ (before : List ℕ) (last : ℕ), block.1 = before ++ [last] ∧
      (mark : ℝ) * (before.map (fun p : ℕ => (p : ℝ))).prod <
        exp (((19 / 40) * length - 3 * ordinaryPhysicalLabel length sample last) / 0.998529) := by
    cases parity
    · exact tailRosserPhysicalBlock_multiplicativeCutoff (by norm_num : (0 : ℝ) < 0.998529)
        (by norm_num) markPositive .lower sample labels member
    · exact tailRosserPhysicalBlock_multiplicativeCutoff (by norm_num : (0 : ℝ) < 0.998529)
        (by norm_num) markPositive .upper sample labels member
  obtain ⟨before, last, split, cutoff⟩ := support
  refine ⟨before, last, split, fun large => cutoff.le.trans ?_⟩
  have blockSublist := (tail_rosserBlock_terminal_support _ member).2.1
  have lastMember : last ∈ ordinaryPrimePrefix ⌊exp ((3 / 32) * length)⌋₊ := by
    apply (Finset.mem_sort (fun (a b : ℕ) => a ≥ b)).mp
    apply blockSublist.subset
    apply List.mem_append_left _
    simp [split]
  have lastPositive : (0 : ℝ) < last := by exact_mod_cast (by omega : 0 < last)
  have expLog : exp (3 * log (last : ℝ)) = (last : ℝ)^3 := by
    rw [show 3 * log (last : ℝ) = log ((last : ℝ)^3) by rw [log_pow]; norm_num,
      exp_log (pow_pos lastPositive _)]
  rw [← expLog, ← exp_sub]
  apply exp_le_exp.mpr
  have labelLower := labels last lastMember large
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 0.998529)).mpr
  linarith only [labelLower]

#print axioms centralOrdinary_lateBlock_cubic_cutoff
#print axioms centralOrdinary_lateBlock_cutoff

end
end UnifiedSievePilot



