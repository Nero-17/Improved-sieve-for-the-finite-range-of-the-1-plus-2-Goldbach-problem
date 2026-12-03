import SprintCentralOrdinaryInitialBlock

namespace UnifiedSievePilot

open Finset Real

noncomputable section

/-- The same actual support above the last-prime finite range uses the
natural cubic cutoff, with the retained exterior mark included. -/
theorem centralOrdinary_earlyBlock_cubic_cutoff {N mark : ℕ}
    (lower : 90 ≤ log (N : ℝ)) (upper : log (N : ℝ) ≤ 108) (markPositive : 0 < mark)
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
        exp (((19 / 40) / 0.9963) * length) / (last : ℝ)^3) := by
  intro length member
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
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 0.9963)).mpr
  linarith only [labelLower]

#print axioms centralOrdinary_earlyBlock_cubic_cutoff


end
end UnifiedSievePilot




