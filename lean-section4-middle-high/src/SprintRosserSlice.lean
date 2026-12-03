import SprintRosserContinuous
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace UnifiedSievePilot

open Set

noncomputable section

theorem rosserLevelTested_succ (startsTested : Bool) (position : ℕ) :
    rosserLevelTested startsTested (position + 1) ↔ rosserLevelTested (!startsTested) position := by
  cases startsTested <;> simp [rosserLevelTested] <;> omega

theorem rosserLevelTested_zero (startsTested : Bool) :
    rosserLevelTested startsTested 0 ↔ startsTested = true := by
  cases startsTested <;> simp [rosserLevelTested]

theorem rosserTestValue_cons_zero {rank : ℕ} (largest : ℝ) (remaining : Fin rank → ℝ) :
    rosserTestValue (Fin.cons largest remaining) 0 = 3 * largest := by
  simp [rosserTestValue]

theorem rosserTestValue_cons_succ {rank : ℕ} (largest : ℝ) (remaining : Fin (rank + 1) → ℝ)
    (position : Fin (rank + 1)) :
    rosserTestValue (Fin.cons largest remaining) position.succ =
      largest + rosserTestValue remaining position := by
  have headBefore : (0 : Fin (rank + 2)) < position.succ := by
    change 0 < position.val + 1
    omega
  simp only [rosserTestValue, Fin.sum_univ_succ, if_pos headBefore,
    Fin.cons_zero, Fin.cons_succ, Fin.succ_lt_succ_iff]
  ring

/-- A first-rejection word with at least two labels is the largest label
passing its test when tested, followed by a first-rejection word of the
other parity at the reduced capacity. -/
theorem continuousFirstRejectionDomain_cons_iff (startsTested : Bool) (rank : ℕ)
    (level lower upper largest : ℝ) (remaining : Fin (rank + 1) → ℝ) :
    Fin.cons largest remaining ∈ continuousFirstRejectionDomain startsTested (rank + 1)
      level lower upper ↔
    largest ∈ Ico lower upper ∧ (startsTested = true → 3 * largest < level) ∧
      remaining ∈ continuousFirstRejectionDomain (!startsTested) rank (level - largest) lower largest := by
  constructor
  · rintro ⟨bounds, decreasing, earlier, tested, failed⟩
    refine ⟨by simpa using bounds 0, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro firstTested
      have passed := earlier 0 (by simp) ((rosserLevelTested_zero startsTested).mpr firstTested)
      simpa only [rosserTestValue_cons_zero] using passed
    · intro position
      refine ⟨?_, ?_⟩
      · simpa only [Fin.cons_succ] using (bounds position.succ).1
      · have headBefore : (0 : Fin (rank + 2)) < position.succ := by
          change 0 < position.val + 1
          omega
        simpa only [Fin.cons_succ, Fin.cons_zero] using decreasing headBefore
    · intro first second ordered
      simpa only [Fin.cons_succ] using decreasing (Fin.succ_lt_succ_iff.mpr ordered)
    · intro position earlierThanLast positionTested
      have passes := earlier position.succ (by simpa using Nat.succ_lt_succ earlierThanLast)
        ((rosserLevelTested_succ startsTested position).mpr positionTested)
      rw [rosserTestValue_cons_succ] at passes
      linarith only [passes]
    · exact (rosserLevelTested_succ startsTested rank).mp tested
    · change level ≤ rosserTestValue (Fin.cons largest remaining) (Fin.last rank).succ at failed
      rw [rosserTestValue_cons_succ] at failed
      linarith only [failed]
  · rintro ⟨largestBound, firstPass, bounds, decreasing, earlier, tested, failed⟩
    refine ⟨?_, ?_, ?_, (rosserLevelTested_succ startsTested rank).mpr tested, ?_⟩
    · intro position
      induction position using Fin.cases with
      | zero => simpa only [Fin.cons_zero] using largestBound
      | succ position =>
        change remaining position ∈ Ico lower upper
        exact ⟨(bounds position).1, (bounds position).2.trans largestBound.2⟩
    · intro first second ordered
      induction first using Fin.cases with
      | zero =>
        induction second using Fin.cases with
        | zero => exact (lt_irrefl _ ordered).elim
        | succ second => simpa only [Fin.cons_zero, Fin.cons_succ] using (bounds second).2
      | succ first =>
        induction second using Fin.cases with
        | zero => exact (not_lt_of_ge (Fin.zero_le _) ordered).elim
        | succ second =>
          simpa only [Fin.cons_succ] using decreasing (Fin.succ_lt_succ_iff.mp ordered)
    · intro position
      induction position using Fin.cases with
      | zero =>
        intro _ testedPosition
        rw [rosserTestValue_cons_zero]
        exact firstPass ((rosserLevelTested_zero startsTested).mp testedPosition)
      | succ position =>
        intro earlierThanLast testedPosition
        change position.val + 1 < rank + 1 at earlierThanLast
        have passes := earlier position (by omega)
          ((rosserLevelTested_succ startsTested position).mp testedPosition)
        rw [rosserTestValue_cons_succ]
        linarith only [passes]
    · change level ≤ rosserTestValue (Fin.cons largest remaining) (Fin.last rank).succ
      rw [rosserTestValue_cons_succ]
      linarith only [failed]

#print axioms continuousFirstRejectionDomain_cons_iff

end

end UnifiedSievePilot
