import Mathlib

namespace UnifiedSievePilot

open Finset

noncomputable section


theorem sprintTailTerminal_largePrime_reciprocal_le {primes : Finset ℕ}
    (above : ∀ p ∈ primes, 251 < p) :
    (∑ p ∈ primes, (1 : ℝ) / (p : ℝ)^3) ≤ 1 / (252 * 251) := by
  let top := max 251 (primes.sup id)
  have contained : primes ⊆ Ioc 251 top := fun p member =>
    mem_Ioc.mpr ⟨above p member, (le_sup (f := id) member).trans (le_max_right _ _)⟩
  have once (p : ℕ) (large : 251 < p) :
      (1 : ℝ) / (p : ℝ)^3 ≤
        (1 / 252) * (1 / ((p : ℝ)-1) - 1 / (p : ℝ)) := by
    have lower : (252 : ℝ) ≤ p := by exact_mod_cast Nat.succ_le_of_lt large
    have positive : (0 : ℝ) < p := by linarith only [lower]
    have previous : (0 : ℝ) < (p : ℝ)-1 := by linarith only [lower]
    calc
      _ ≤ (1 / 252) * (1 / (p : ℝ)^2) := by
        rw [show (1 : ℝ) / (p : ℝ)^3 = (1 / (p : ℝ)) * (1 / (p : ℝ)^2) by
          field_simp [positive.ne']]
        exact mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (by norm_num) lower) (by positivity)
      _ ≤ (1 / 252) * (1 / (((p : ℝ)-1) * p)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply one_div_le_one_div_of_le (mul_pos previous positive)
        nlinarith only [positive]
      _ = _ := by field_simp [positive.ne', previous.ne']; ring
  have telescope (count : ℕ) :
      (∑ p ∈ Ioc 251 (251 + count), (1 / ((p : ℝ)-1) - 1 / (p : ℝ))) =
        (1 / 251 : ℝ) - 1 / ((251 + count : ℕ) : ℝ) := by
    induction count with
    | zero => simp
    | succ count ih =>
      rw [Nat.add_succ, sum_Ioc_succ_top (by omega), ih]
      push_cast
      rw [show (251 : ℝ) + (count : ℝ) + 1 - 1 = 251 + count by ring]
      ring
  have endSum := telescope (top - 251)
  have startToEnd : 251 ≤ top := le_max_left _ _
  rw [Nat.add_sub_of_le startToEnd] at endSum
  calc
    _ ≤ ∑ p ∈ Ioc 251 top, (1 : ℝ) / (p : ℝ)^3 :=
      sum_le_sum_of_subset_of_nonneg contained (fun _ _ _ => by positivity)
    _ ≤ ∑ p ∈ Ioc 251 top, (1 / 252) * (1 / ((p : ℝ)-1) - 1 / (p : ℝ)) :=
      sum_le_sum (fun p member => once p (mem_Ioc.mp member).1)
    _ = (1 / 252) * (1 / 251 - 1 / (top : ℝ)) := by rw [← mul_sum, endSum]
    _ ≤ _ := by
      calc
        _ ≤ (1 / 252 : ℝ) * (1 / 251) :=
          mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by norm_num)
        _ = _ := by norm_num


#print axioms sprintTailTerminal_largePrime_reciprocal_le

end

end UnifiedSievePilot
