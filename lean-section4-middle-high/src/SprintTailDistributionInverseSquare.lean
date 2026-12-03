import Mathlib

namespace UnifiedSievePilot

open Finset

/-- The integer square-reciprocal tail above a real cutoff costs less than
the reciprocal of its integer part, even for sparse finite supports. -/
theorem tail_distribution_inverseSquare_le (support : Finset ℕ) {cutoff : ℝ}
    (cutoffLarge : 2 ≤ cutoff) (above : ∀ p ∈ support, cutoff < (p : ℝ)) :
    (∑ p ∈ support, (1 : ℝ) / (p : ℝ)^2) ≤ 2 / cutoff := by
  let start := ⌊cutoff⌋₊
  let last := max start (support.sup id)
  have cutoffNonneg : 0 ≤ cutoff := by linarith only [cutoffLarge]
  have initial : 1 ≤ start := (Nat.le_floor_iff cutoffNonneg).mpr (by norm_num; linarith only [cutoffLarge])
  have initialPositive : (0 : ℝ) < start := Nat.cast_pos.mpr initial
  have initialAtLeast : cutoff / 2 ≤ (start : ℝ) := by
    have floorLower := Nat.lt_floor_add_one cutoff
    linarith only [floorLower, cutoffLarge]
  have included : support ⊆ Ioc start last := by
    intro p member
    have smaller : start < p := by
      exact_mod_cast (Nat.floor_le cutoffNonneg).trans_lt (above p member)
    exact mem_Ioc.mpr ⟨smaller, (le_sup (f := id) member).trans (le_max_right _ _)⟩
  have once (p : ℕ) (greater : start < p) :
      (1 : ℝ) / (p : ℝ)^2 ≤ 1 / ((p : ℝ) - 1) - 1 / (p : ℝ) := by
    have positive : (1 : ℝ) < p := by exact_mod_cast initial.trans_lt greater
    have before : 0 < (p : ℝ) - 1 := by linarith only [positive]
    have pos : 0 < (p : ℝ) := by linarith only [positive]
    calc
      _ ≤ 1 / (((p : ℝ) - 1) * p) := by
        apply one_div_le_one_div_of_le (mul_pos before pos)
        nlinarith only [pos]
      _ = _ := by field_simp [pos.ne', before.ne']; ring
  have blocks (count : ℕ) :
      (∑ p ∈ Ioc start (start + count), ((1 : ℝ) / ((p : ℝ) - 1) - 1 / (p : ℝ))) =
      1 / (start : ℝ) - 1 / ((start + count : ℕ) : ℝ) := by
    induction count with
    | zero => simp
    | succ count ih =>
      rw [Nat.add_succ, sum_Ioc_succ_top (by omega), ih]
      push_cast
      rw [show (start : ℝ) + (count : ℝ) + 1 - 1 = start + count by ring]
      ring
  have telescope := blocks (last - start)
  rw [Nat.add_sub_of_le (le_max_left _ _ : start ≤ last)] at telescope
  calc
    _ ≤ ∑ p ∈ Ioc start last, (1 : ℝ) / (p : ℝ)^2 :=
      sum_le_sum_of_subset_of_nonneg included (fun _ _ _ => by positivity)
    _ ≤ ∑ p ∈ Ioc start last, ((1 : ℝ) / ((p : ℝ) - 1) - 1 / (p : ℝ)) :=
      sum_le_sum (fun p member => once p (mem_Ioc.mp member).1)
    _ ≤ 1 / (start : ℝ) := telescope.le.trans (sub_le_self _ (by positivity))
    _ ≤ 1 / (cutoff / 2) := one_div_le_one_div_of_le (by linarith only [cutoffLarge]) initialAtLeast
    _ = _ := by ring

#print axioms tail_distribution_inverseSquare_le

end UnifiedSievePilot
