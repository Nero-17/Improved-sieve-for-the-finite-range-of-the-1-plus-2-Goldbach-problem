import SwitchedSpectralEnvelope
import Mathlib.Data.Nat.Factorization.Basic

namespace UnifiedSievePilot

def switchedRoundedRatioProduct (unit : ℕ) (num denom : ℕ → ℕ) : List ℕ → ℕ
  | [] => unit
  | p :: ps => (switchedRoundedRatioProduct unit num denom ps * num p + denom p - 1) / denom p

/-- The actual product of local rational masses lies below the upward
integer recurrence used for that coordinate of the spectrum table. -/
theorem switchedRoundedRatioProduct_sound {unit : ℕ} (positive : 0 < unit) (num denom : ℕ → ℕ)
    (primes : List ℕ) (denPositive : ∀ p ∈ primes, 0 < denom p) :
    (primes.map fun p : ℕ => (num p : ℝ) / denom p).prod ≤
      (switchedRoundedRatioProduct unit num denom primes : ℝ) / unit := by
  have unitPositive : (0 : ℝ) < unit := by exact_mod_cast positive
  induction primes with
  | nil => simp [switchedRoundedRatioProduct, unitPositive.ne']
  | cons p ps ih =>
    have remainder := ih fun q member => denPositive q (List.mem_cons_of_mem _ member)
    have localPositive := denPositive p (by simp)
    have localRealPositive : (0 : ℝ) < denom p := by exact_mod_cast localPositive
    have ceiling := switchedCeilDivide_spec (switchedRoundedRatioProduct unit num denom ps * num p)
      (denom p) localPositive
    have asReal :
        (switchedRoundedRatioProduct unit num denom ps : ℝ) * num p ≤
          (switchedRoundedRatioProduct unit num denom (p :: ps) : ℝ) * denom p := by
      exact_mod_cast ceiling
    simp only [List.map_cons, List.prod_cons]
    calc
      _ ≤ ((num p : ℝ) / denom p) * ((switchedRoundedRatioProduct unit num denom ps : ℝ) / unit) :=
        mul_le_mul_of_nonneg_left remainder (div_nonneg (Nat.cast_nonneg _) localRealPositive.le)
      _ = ((switchedRoundedRatioProduct unit num denom ps : ℝ) * num p / denom p) / unit := by ring
      _ ≤ _ := div_le_div_of_nonneg_right ((div_le_iff₀ localRealPositive).mpr asReal) unitPositive.le

theorem switchedRadialTicks_sound (primes : List ℕ) (large : ∀ p ∈ primes, 2 < p) :
    (primes.map fun p : ℕ => 1 / ((p : ℝ) - 2)).prod ≤
      (switchedRoundedRatioProduct (10 ^ 12) (fun _ => 1) (· - 2) primes : ℝ) / (10 : ℝ) ^ 12 := by
  have bound := switchedRoundedRatioProduct_sound (by decide : 0 < (10 : ℕ)^12)
    (fun _ => 1) (· - 2) primes (fun p member => Nat.sub_pos_of_lt (large p member))
  push_cast at bound
  convert bound using 1
  · congr 1
    apply List.map_congr_left
    intro p member
    rw [Nat.cast_sub (large p member).le, Nat.cast_ofNat]
  · norm_num

theorem switchedCommonTicks_sound (primes : List ℕ) (large : ∀ p ∈ primes, 3 ≤ p) :
    (primes.map fun p : ℕ => ((p : ℝ) - 3) / ((p : ℝ) - 2)).prod ≤
      (switchedRoundedRatioProduct (10 ^ 12) (· - 3) (· - 2) primes : ℝ) / (10 : ℝ) ^ 12 := by
  have bound := switchedRoundedRatioProduct_sound (by decide : 0 < (10 : ℕ)^12)
    (· - 3) (· - 2) primes (fun p member => Nat.sub_pos_of_lt (by have := large p member; omega))
  push_cast at bound
  convert bound using 1
  · congr 1
    apply List.map_congr_left
    intro p member
    rw [Nat.cast_sub (large p member), Nat.cast_sub (by have := large p member; omega),
      Nat.cast_ofNat, Nat.cast_ofNat]
  · norm_num

theorem switchedSpacingTicks_sound (primes : List ℕ) (large : ∀ p ∈ primes, 3 ≤ p) :
    (primes.map fun p : ℕ => (2 * (p : ℝ) - 3) / ((p : ℝ) * ((p : ℝ) - 2))).prod ≤
      (switchedRoundedRatioProduct (10 ^ 12) (fun p => 2 * p - 3) (fun p => p * (p - 2)) primes : ℝ) /
        (10 : ℝ) ^ 12 := by
  have bound := switchedRoundedRatioProduct_sound (by decide : 0 < (10 : ℕ)^12)
    (fun p => 2 * p - 3) (fun p => p * (p - 2)) primes
    (fun p member => Nat.mul_pos (by have := large p member; omega) (Nat.sub_pos_of_lt (by have := large p member; omega)))
  push_cast at bound
  convert bound using 1
  · congr 1
    apply List.map_congr_left
    intro p member
    rw [Nat.cast_sub (by have := large p member; omega), Nat.cast_sub (by have := large p member; omega)]
    push_cast
    rfl
  · norm_num

#print axioms switchedRadialTicks_sound
#print axioms switchedCommonTicks_sound
#print axioms switchedSpacingTicks_sound

end UnifiedSievePilot
