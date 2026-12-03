import SprintCentralOrdinaryFiberStructure
import SprintCentralOrdinaryEarlyBlock

namespace UnifiedSievePilot

open Finset Real ChenSections
open scoped Classical BigOperators

noncomputable section

private theorem centralOrdinary_real_word_product (word : List ℕ) :
    (word.map (fun p : ℕ => (p : ℝ))).prod = (word.prod : ℕ) := by
  induction word with
  | nil => simp
  | cons p rest ih => simp only [List.map_cons, List.prod_cons, Nat.cast_mul, ih]

private theorem centralOrdinary_equal_appended_word {a b : List ℕ} {p q : ℕ}
    (equality : a ++ [p] = b ++ [q]) : a = b ∧ p = q := by
  have last := congrArg List.reverse equality
  simpa only [List.reverse_append, List.reverse_singleton, List.singleton_append,
    List.cons.injEq, List.reverse_inj, and_comm] using last

theorem centralOrdinary_earlyPhysicalFiber_cutoffs
    {N mark last : ℕ} (lower : 90 ≤ log (N : ℝ)) (upper : log (N : ℝ) ≤ 108) (positiveMark : 0 < mark)
    (sample : ℕ → ℝ) (unit : ∀ p, 0 ≤ sample p ∧ sample p ≤ 1)
    {word : List ℕ} (member : word ∈ tailDistributionPreviousFiber N mark last sample) :
    let length := log (N : ℝ)
    ((mark * word.prod : ℕ) : ℝ) ≤ exp (((19 / 40) / 0.9963) * length -
      (3 * 0.7397 / (0.9987 * ordinaryPrimeVolumeBefore (last : ℝ))) /
        (1 - sample last / ((last : ℝ) - 1))) ∧
    (13 ≤ last → ((mark * word.prod : ℕ) : ℝ) ≤
      exp (((19 / 40) / 0.9963) * length) / (last : ℝ)^3) := by
  intro length
  obtain ⟨_, _, _, _, children, actual⟩ := centralOrdinary_physicalFiber_structure member
  have blocks : (word ++ [last], children) ∈ tailRosserTerminalBlocks
      (actualLabelPass (ordinaryPhysicalLabel length sample) (ordinaryMarkedLevel length mark))
      (if mark = 1 then false else true)
      ((ordinaryPrimePrefix ⌊exp ((3 / 32) * length)⌋₊).sort (· ≥ ·)) [] := actual
  have finite := fun parity => centralOrdinary_initialBlock_cutoff lower upper positiveMark parity sample unit
    (block := (word ++ [last], children))
  have cubic := fun parity => centralOrdinary_earlyBlock_cubic_cutoff lower upper positiveMark parity sample unit
    (block := (word ++ [last], children))
  have finiteBound : ∃ (earlier : List ℕ) (p : ℕ), word ++ [last] = earlier ++ [p] ∧
      (mark : ℝ) * (earlier.map (fun p : ℕ => (p : ℝ))).prod / exp (((19 / 40) / 0.9963) * length) ≤
        exp (-(3 * 0.7397 / (0.9987 * ordinaryPrimeVolumeBefore (p : ℝ) * (1 - sample p / ((p : ℝ) - 1))))) := by
    by_cases root : mark = 1
    · rw [if_pos root] at blocks
      exact finite .lower blocks
    · rw [if_neg root] at blocks
      exact finite .upper blocks
  have cubicBound : ∃ (earlier : List ℕ) (p : ℕ), word ++ [last] = earlier ++ [p] ∧ (13 ≤ p →
      (mark : ℝ) * (earlier.map (fun p : ℕ => (p : ℝ))).prod ≤
        exp (((19 / 40) / 0.9963) * length) / (p : ℝ)^3) := by
    by_cases root : mark = 1
    · rw [if_pos root] at blocks
      exact cubic .lower blocks
    · rw [if_neg root] at blocks
      exact cubic .upper blocks
  obtain ⟨earlier, p, split, finitePrice⟩ := finiteBound
  obtain ⟨rfl, rfl⟩ := centralOrdinary_equal_appended_word split
  obtain ⟨earlier, p, split, cubicPrice⟩ := cubicBound
  obtain ⟨rfl, rfl⟩ := centralOrdinary_equal_appended_word split
  rw [Nat.cast_mul, ← centralOrdinary_real_word_product]
  refine ⟨?_, cubicPrice⟩
  have normalized := (div_le_iff₀ (exp_pos _)).mp finitePrice
  rw [← exp_add, ← div_div] at normalized
  simpa only [sub_eq_add_neg, add_comm] using normalized

#print axioms centralOrdinary_earlyPhysicalFiber_cutoffs

end
end UnifiedSievePilot


