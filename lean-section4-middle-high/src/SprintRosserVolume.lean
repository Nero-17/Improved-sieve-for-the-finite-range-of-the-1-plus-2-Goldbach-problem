import OrdinaryPrefix

namespace UnifiedSievePilot

open Finset

noncomputable section

/-- Coordinates after the exact head, with the left-hand convention at a
prime endpoint used in the manuscript's volume. -/
def rosserTailBefore (endpoint : ℝ) : Finset ℕ := by
  classical
  exact (Finset.range (⌈endpoint⌉₊ + 1)).filter
    (fun p : ℕ => 7 < p ∧ p.Prime ∧ (p : ℝ) < endpoint)

theorem ordinaryPrimeVolumeBefore_split_head {endpoint : ℝ} (aboveHead : (7 : ℝ) < endpoint) :
    ordinaryPrimeVolumeBefore endpoint =
      (5 / 16 : ℝ) * ∏ p ∈ rosserTailBefore endpoint, (1 - 1 / ((p : ℝ) - 1)) := by
  classical
  let head : Finset ℕ := {3, 5, 7}
  have headMembers (p : ℕ) : p ∈ head ↔ p = 3 ∨ p = 5 ∨ p = 7 := by simp [head]
  have belowCeil : 7 ≤ ⌈endpoint⌉₊ := by
    exact_mod_cast aboveHead.le.trans (Nat.le_ceil endpoint)
  have support : (Finset.range (⌈endpoint⌉₊ + 1)).filter
      (fun p : ℕ => 2 < p ∧ p.Prime ∧ (p : ℝ) < endpoint) = head ∪ rosserTailBefore endpoint := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, rosserTailBefore, headMembers]
    constructor
    · rintro ⟨belowRange, aboveTwo, prime, belowEndpoint⟩
      by_cases large : 7 < p
      · exact Or.inr ⟨belowRange, large, prime, belowEndpoint⟩
      · left
        have choices : p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 := by omega
        rcases choices with rfl | rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact False.elim ((by decide : ¬ Nat.Prime 4) prime)
        · exact Or.inr (Or.inl rfl)
        · exact False.elim ((by decide : ¬ Nat.Prime 6) prime)
        · exact Or.inr (Or.inr rfl)
    · rintro (small | ⟨belowRange, aboveSeven, prime, belowEndpoint⟩)
      · rcases small with rfl | rfl | rfl
        · exact ⟨by omega, by decide, by decide, (by norm_num : (3 : ℝ) < 7).trans aboveHead⟩
        · exact ⟨by omega, by decide, by decide, (by norm_num : (5 : ℝ) < 7).trans aboveHead⟩
        · exact ⟨by omega, by decide, by decide, aboveHead⟩
      · exact ⟨belowRange, by omega, prime, belowEndpoint⟩
  have noOverlap : Disjoint head (rosserTailBefore endpoint) := by
    rw [Finset.disjoint_left]
    intro p member tailMember
    have above := (Finset.mem_filter.mp tailMember).2.1
    rcases (headMembers p).mp member with rfl | rfl | rfl <;> omega
  unfold ordinaryPrimeVolumeBefore
  rw [support, Finset.prod_union noOverlap]
  norm_num [head, Finset.prod_insert]

theorem rosserTailBefore_eq_closed {endpoint : ℝ} (nonnegative : 0 ≤ endpoint)
    (noPrimeAtEndpoint : ∀ p : ℕ, p.Prime → endpoint ≠ (p : ℝ)) :
    rosserTailBefore endpoint = ordinaryPrimePrefix ⌊endpoint⌋₊ := by
  classical
  ext p
  simp only [rosserTailBefore, ordinaryPrimePrefix, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨_, aboveHead, prime, below⟩
    have floorBound := (Nat.le_floor_iff nonnegative).mpr below.le
    exact ⟨by omega, aboveHead, prime⟩
  · rintro ⟨floorBound, aboveHead, prime⟩
    have below : (p : ℝ) ≤ endpoint :=
      (Nat.le_floor_iff nonnegative).mp (by omega : p ≤ ⌊endpoint⌋₊)
    have ceilBound : p ≤ ⌈endpoint⌉₊ := by exact_mod_cast below.trans (Nat.le_ceil endpoint)
    exact ⟨by omega, aboveHead, prime, lt_of_le_of_ne below (noPrimeAtEndpoint p prime).symm⟩

/-- The full, fully active survival volume at an actual integer's moving
Rosser cutoff is the exact head volume times the product on the tail list. -/
theorem ordinaryPrimeVolumeBefore_integer_cutoff {number : ℕ} (positive : 0 < number)
    (aboveHead : (7 : ℝ) < Real.exp ((3 / 32 : ℝ) * Real.log (number : ℝ))) :
    let cutoff := Real.exp ((3 / 32 : ℝ) * Real.log (number : ℝ))
    ordinaryPrimeVolumeBefore cutoff =
      (5 / 16 : ℝ) * ∏ p ∈ ordinaryPrimePrefix ⌊cutoff⌋₊, (1 - 1 / ((p : ℝ) - 1)) := by
  intro cutoff
  rw [ordinaryPrimeVolumeBefore_split_head aboveHead,
    rosserTailBefore_eq_closed (Real.exp_pos _).le (fun _ prime => ordinaryPrimeCutoff_ne_prime positive prime)]

#print axioms ordinaryPrimeVolumeBefore_split_head
#print axioms rosserTailBefore_eq_closed
#print axioms ordinaryPrimeVolumeBefore_integer_cutoff

end

end UnifiedSievePilot
