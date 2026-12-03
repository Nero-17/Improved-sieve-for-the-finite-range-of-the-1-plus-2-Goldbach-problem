import SprintCentralActualVolume
import SprintSecantReciprocalCorrection
import ChenSections.MiddleRevisedPrimeReciprocal

namespace UnifiedSievePilot

open Finset Real ChenSections.MiddleRevised
open scoped Classical

noncomputable section

private theorem centralVolume_reciprocal_difference {prime : ℕ} (large : 202 ≤ prime) :
    (1 : ℝ) / ((prime : ℝ) - 2) ≤
      1 / (prime : ℝ) + (201 / 100) * (1 / ((prime : ℝ) - 1) - 1 / (prime : ℝ)) := by
  have realLarge : (202 : ℝ) ≤ prime := by exact_mod_cast large
  have positive : 0 < (prime : ℝ) := by linarith only [realLarge]
  have minusOne : 0 < (prime : ℝ) - 1 := by linarith only [realLarge]
  have minusTwo : 0 < (prime : ℝ) - 2 := by linarith only [realLarge]
  have difference : 0 ≤ 1 / ((prime : ℝ) - 1) - 1 / (prime : ℝ) :=
    sub_nonneg.mpr (div_le_div_of_nonneg_left zero_le_one minusOne (by linarith))
  have ratio : 2 * ((prime : ℝ) - 1) / ((prime : ℝ) - 2) ≤ 201 / 100 :=
    (div_le_iff₀ minusTwo).mpr (by linarith only [realLarge])
  have exactDifference : (1 : ℝ) / ((prime : ℝ) - 2) - 1 / (prime : ℝ) =
      (2 * ((prime : ℝ) - 1) / ((prime : ℝ) - 2)) *
        (1 / ((prime : ℝ) - 1) - 1 / (prime : ℝ)) := by
    field_simp [positive.ne', minusOne.ne', minusTwo.ne']
    ring
  have bound := exactDifference.trans_le (mul_le_mul_of_nonneg_right ratio difference)
  linarith only [bound]

/-- The difference between the actual product charge and the usual prime
reciprocal mass is paid once, using the telescoped correction for 1/(p-1). -/
theorem centralVolume_shifted_reciprocal_le {anchor : ℕ} {right : ℝ}
    (large : 201 ≤ anchor) (composite : ¬anchor.Prime) (ordered : (anchor : ℝ) ≤ right) :
    (∑ p ∈ centralVolumePrimesBefore right \ centralVolumePrimesBefore (anchor : ℝ),
        1 / ((p : ℝ) - 2)) ≤ reciprocalPrimeMass (anchor : ℝ) right + (201 / 100) / (anchor : ℝ) := by
  let primes := (Ioc anchor ⌊right⌋₊).filter Nat.Prime
  have nonnegative : 0 ≤ right := (Nat.cast_nonneg anchor).trans ordered
  have floors : anchor ≤ ⌊right⌋₊ := (Nat.le_floor_iff nonnegative).2 ordered
  have included : centralVolumePrimesBefore right \ centralVolumePrimesBefore (anchor : ℝ) ⊆ primes := by
    intro p member
    obtain ⟨before, excluded⟩ := mem_sdiff.mp member
    obtain ⟨_, odd, prime, strictRight⟩ := mem_filter.mp before
    have anchorLe : anchor ≤ p := by
      by_contra! below
      apply excluded
      have realBelow : (p : ℝ) < anchor := by exact_mod_cast below
      exact mem_filter.mpr ⟨mem_range.mpr ((Nat.lt_ceil.mpr realBelow).trans (Nat.lt_succ_self _)),
        odd, prime, realBelow⟩
    have after : anchor < p := lt_of_le_of_ne anchorLe (fun equal => composite (equal.symm ▸ prime))
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨after, (Nat.le_floor_iff nonnegative).2 strictRight.le⟩, prime⟩
  have cap (p : ℕ) (member : p ∈ primes) : 202 ≤ p := by
    have after := (mem_Ioc.mp (mem_filter.mp member).1).1
    omega
  have expanded := sum_le_sum (s := primes) fun p member =>
    centralVolume_reciprocal_difference (cap p member)
  rw [sum_add_distrib, ← mul_sum, sum_sub_distrib] at expanded
  have shape := highSquareGross_oneOverSub_le_oneOver
    (weight := fun _ => 1) (by omega : 0 < anchor) floors (by simp)
  have correction :
      (∑ p ∈ primes, (1 : ℝ) / ((p : ℝ) - 1)) - (∑ p ∈ primes, (1 : ℝ) / (p : ℝ)) ≤ 1 / anchor := by
    change (∑ p ∈ primes, (1 : ℝ) / ((p : ℝ) - 1)) ≤
      (∑ p ∈ primes, (1 : ℝ) / (p : ℝ)) + 1 / anchor at shape
    linarith only [shape]
  have combined := mul_le_mul_of_nonneg_left correction (by norm_num : (0 : ℝ) ≤ 201 / 100)
  have identity : reciprocalPrimeMass (anchor : ℝ) right = ∑ p ∈ primes, (1 : ℝ) / (p : ℝ) := by
    simp only [primes, reciprocalPrimeMass, Nat.floor_natCast]
  have scaled : (201 / 100 : ℝ) * (1 / (anchor : ℝ)) = (201 / 100) / (anchor : ℝ) := by ring
  rw [scaled] at combined
  have nonnegShift (p : ℕ) (member : p ∈ primes) : 0 ≤ 1 / ((p : ℝ) - 2) := by
    have realLarge : (202 : ℝ) ≤ p := by exact_mod_cast cap p member
    exact div_nonneg zero_le_one (by linarith only [realLarge])
  apply (sum_le_sum_of_subset_of_nonneg included (fun p member _ => nonnegShift p member)).trans
  rw [identity]
  linarith only [expanded, combined]

#print axioms centralVolume_shifted_reciprocal_le

end

end UnifiedSievePilot
