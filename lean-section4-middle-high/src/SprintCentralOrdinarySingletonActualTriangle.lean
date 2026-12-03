import SprintTailDistributionLastPrimeData
import SprintTailTerminalSecondary

namespace UnifiedSievePilot

open Finset Real
open scoped Classical BigOperators

noncomputable section

private theorem centralSingleton_triangular_count (values : Finset ℕ) :
    (∑ r ∈ values, (1 + ((values.filter fun p => p < r).card : ℝ))) =
      (values.card : ℝ) * ((values.card : ℝ) + 1) / 2 := by
  let pair := fun r p : ℕ => if p < r then (1 : ℝ) else 0
  have oneSide (r : ℕ) : ((values.filter fun p => p < r).card : ℝ) = ∑ p ∈ values, pair r p := by
    unfold pair
    rw [← sum_filter]
    simp
  have each (r : ℕ) (member : r ∈ values) :
      (∑ p ∈ values, (pair r p + pair p r)) = (values.card : ℝ) - 1 := by
    have compare (p : ℕ) (hp : p ∈ values) : pair r p + pair p r = 1 - (if p = r then (1 : ℝ) else 0) := by
      rcases lt_trichotomy p r with below | rfl | above
      · simp only [pair, if_pos below, if_neg (not_lt_of_ge below.le), if_neg below.ne, add_zero, sub_zero]
      · simp [pair]
      · simp only [pair, if_neg (not_lt_of_ge above.le), if_pos above, if_neg above.ne.symm, zero_add, sub_zero]
    rw [sum_congr rfl compare, sum_sub_distrib]
    simp [member, nsmul_eq_mul]
  have transposed : (∑ r ∈ values, ∑ p ∈ values, pair p r) = ∑ r ∈ values, ∑ p ∈ values, pair r p :=
    sum_comm
  have twice : (∑ r ∈ values, ∑ p ∈ values, pair r p) + (∑ r ∈ values, ∑ p ∈ values, pair r p) =
      (values.card : ℝ) * ((values.card : ℝ) - 1) := by
    nth_rw 2 [← transposed]
    rw [← sum_add_distrib]
    simp_rw [← sum_add_distrib]
    rw [sum_congr rfl each, sum_const, nsmul_eq_mul]
  simp_rw [oneSide]
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one]
  linarith only [twice]

/-- The optional child cost at each last prime fits the triangular number
of ordered pairs inside its common prime cap. -/
theorem centralSingleton_child_triangle (candidates : Finset ℕ) {cutoff : ℝ}
    (positive : 0 ≤ cutoff) (support : ∀ r ∈ candidates, r.Prime ∧ (r : ℝ) ≤ cutoff) :
    (∑ r ∈ candidates, sprintTailTerminalChildMass (tailLastPrimeChildren r)) ≤
      (((Icc 0 ⌊cutoff⌋₊).filter Nat.Prime).card : ℝ) *
        ((((Icc 0 ⌊cutoff⌋₊).filter Nat.Prime).card : ℝ) + 1) / 2 := by
  let values := (Icc 0 ⌊cutoff⌋₊).filter Nat.Prime
  have included : candidates ⊆ values := by
    intro r hr
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _, (Nat.le_floor_iff positive).mpr (support r hr).2⟩,
      (support r hr).1⟩
  have each (r : ℕ) (member : r ∈ candidates) :
      sprintTailTerminalChildMass (tailLastPrimeChildren r) ≤ 1 + ((values.filter fun p => p < r).card : ℝ) := by
    have children : tailLastPrimeChildren r ⊆ values.filter (fun p => p < r) := by
      intro p hp
      obtain ⟨below, _, prime⟩ := mem_filter.mp hp
      have inside := (mem_Icc.mp (mem_filter.mp (included member)).1).2
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _, (mem_range.mp below).le.trans inside⟩,
        prime⟩, mem_range.mp below⟩
    have compare : ((tailLastPrimeChildren r).card : ℝ) ≤ (values.filter fun p => p < r).card := by
      exact_mod_cast card_le_card children
    have mass := sprintTailTerminal_childMass_le_card (children := tailLastPrimeChildren r) (fun p hp =>
      (show 3 ≤ 11 by decide).trans (mem_filter.mp hp).2.1)
    exact mass.trans (by linarith only [compare])
  calc
    _ ≤ ∑ r ∈ candidates, (1 + ((values.filter fun p => p < r).card : ℝ)) := sum_le_sum each
    _ ≤ ∑ r ∈ values, (1 + ((values.filter fun p => p < r).card : ℝ)) :=
      sum_le_sum_of_subset_of_nonneg included (fun _ _ _ => by positivity)
    _ = _ := centralSingleton_triangular_count values

#print axioms centralSingleton_child_triangle

end
end UnifiedSievePilot
