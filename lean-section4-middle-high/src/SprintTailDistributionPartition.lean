import OrdinaryRosser
import Mathlib.Tactic

namespace UnifiedSievePilot

private theorem tailWordSplitLast (word : List ℕ) (nonempty : word ≠ []) :
    ∃ predecessors last, word = predecessors ++ [last] := by
  induction word with
  | nil => exact (nonempty rfl).elim
  | cons p rest ih =>
    by_cases empty : rest = []
    · exact ⟨[], p, by simp [empty]⟩
    · obtain ⟨predecessors, last, split⟩ := ih empty
      exact ⟨p :: predecessors, last, by simp only [split, List.cons_append]⟩

private theorem tailWordSplitLastTwo (word : List ℕ) (atLeastTwo : 2 ≤ word.length) :
    ∃ predecessors penultimate last, word = predecessors ++ [penultimate, last] := by
  induction word with
  | nil => simp at atLeastTwo
  | cons p rest ih =>
    by_cases longTail : 2 ≤ rest.length
    · obtain ⟨predecessors, penultimate, last, split⟩ := ih longTail
      exact ⟨p :: predecessors, penultimate, last, by simp only [split, List.cons_append]⟩
    · cases rest with
      | nil => simp at atLeastTwo
      | cons q tail =>
        have short : tail.length = 0 := by
          simp only [List.length_cons] at longTail
          omega
        have empty : tail = [] := List.length_eq_zero_iff.mp short
        exact ⟨[], p, q, by simp [empty]⟩

/-- Partition a nontrivial physical Rosser word at its last tested prime. At
most one smaller untested child remains. The marked upper lane separately
has one exterior prime, so the physical preceding product is odd in both lanes. -/
theorem tail_rosser_last_tested_partition (parity : OrdinaryParity) (word : List ℕ)
    (long : 2 ≤ word.length) :
    ∃ predecessors checked suffix,
      word = predecessors ++ checked :: suffix ∧ suffix.length ≤ 1 ∧
      parity.tested (1 + predecessors.length) ∧
      (predecessors.length + (if parity = .upper then 1 else 0)) % 2 = 1 := by
  by_cases lastTested : parity.tested word.length
  · have nonempty : word ≠ [] := by rintro rfl; simp at long
    obtain ⟨predecessors, last, split⟩ := tailWordSplitLast word nonempty
    have length : word.length = predecessors.length + 1 := by rw [split]; simp
    refine ⟨predecessors, last, [], split, by simp, ?_, ?_⟩
    · convert lastTested using 1 <;> omega
    · cases parity <;> simp [OrdinaryParity.tested] at lastTested ⊢ <;> omega
  · obtain ⟨predecessors, penultimate, last, split⟩ := tailWordSplitLastTwo word long
    have length : word.length = predecessors.length + 2 := by rw [split]; simp
    refine ⟨predecessors, penultimate, [last], split, by simp, ?_, ?_⟩
    all_goals cases parity <;> simp [OrdinaryParity.tested] at lastTested ⊢ <;> omega

end UnifiedSievePilot

#print axioms UnifiedSievePilot.tail_rosser_last_tested_partition
