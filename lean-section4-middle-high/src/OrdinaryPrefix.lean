import OrdinaryRosser
import Mathlib.Data.Nat.Factorization.Basic

namespace UnifiedSievePilot

def ordinaryPrimePrefix (cap : ℕ) : Finset ℕ :=
  (Finset.range (cap + 1)).filter (fun p : ℕ => 7 < p ∧ p.Prime)

private theorem ordinaryPrimePrefixes_77_80 :
    ordinaryPrimePrefix 77 = ordinaryPrimePrefix 73 ∧
      ordinaryPrimePrefix 78 = ordinaryPrimePrefix 73 := by
  decide +kernel

private theorem ordinaryPilot_leftExp : (77 : ℝ) ≤ Real.exp ((3 / 32 : ℝ) * (4643 / 100)) := by
  have series := Real.sum_le_exp_of_nonneg (x := (13929 / 25600 : ℝ)) (by norm_num) 6
  norm_num [Finset.sum_range_succ, Nat.factorial] at series
  have bound : (1722 / 1000 : ℝ) ≤ Real.exp (13929 / 25600) := by linarith only [series]
  calc
    _ ≤ (1722 / 1000 : ℝ) ^ 8 := by norm_num
    _ ≤ Real.exp (13929 / 25600) ^ 8 := pow_le_pow_left₀ (by norm_num) bound 8
    _ = _ := by rw [← Real.exp_nat_mul]; congr 1; norm_num

private theorem ordinaryPilot_rightExp : Real.exp ((3 / 32 : ℝ) * (4667 / 100)) < (80 : ℝ) := by
  have series := Real.exp_bound' (x := (14001 / 25600 : ℝ)) (n := 6)
    (by norm_num) (by norm_num) (by decide)
  norm_num [Finset.sum_range_succ, Nat.factorial] at series
  have bound : Real.exp (14001 / 25600) ≤ (1728 / 1000 : ℝ) := by linarith only [series]
  calc
    _ = Real.exp (14001 / 25600) ^ 8 := by rw [← Real.exp_nat_mul]; congr 1; norm_num
    _ ≤ (1728 / 1000 : ℝ) ^ 8 := pow_le_pow_left₀ (Real.exp_pos _).le bound 8
    _ < _ := by norm_num

theorem ordinaryPilot_primeCutoff {length : ℝ}
    (left : (4643 / 100 : ℝ) ≤ length) (right : length ≤ (4667 / 100 : ℝ)) :
    77 ≤ Real.exp ((3 / 32 : ℝ) * length) ∧ Real.exp ((3 / 32 : ℝ) * length) < 80 :=
  ⟨ordinaryPilot_leftExp.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left left (by norm_num))),
   (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left right (by norm_num))).trans_lt ordinaryPilot_rightExp⟩

/-- The endpoint induced by a natural input is never a prime. In particular,
the strict and closed sides of the sieve volume agree for the actual sample. -/
theorem ordinaryPrimeCutoff_ne_prime {number prime : ℕ}
    (positive : 0 < number) (primeNumber : prime.Prime) :
    Real.exp ((3 / 32 : ℝ) * Real.log (number : ℝ)) ≠ (prime : ℝ) := by
  intro equality
  have asPower : (Real.exp ((3 / 32 : ℝ) * Real.log (number : ℝ))) ^ (32 : ℕ) =
      (number : ℝ) ^ (3 : ℕ) := by
    calc
      _ = Real.exp (3 * Real.log (number : ℝ)) := by
        rw [← Real.exp_nat_mul]
        congr 1
        push_cast
        ring
      _ = _ := by
        simpa only [Nat.cast_ofNat, Real.exp_log (Nat.cast_pos.mpr positive)] using
          Real.exp_nat_mul (Real.log (number : ℝ)) 3
  rw [equality] at asPower
  have asNat : prime ^ (32 : ℕ) = number ^ (3 : ℕ) := by exact_mod_cast asPower
  have valuation := congrArg (fun value : ℕ => value.factorization prime) asNat
  change (prime ^ (32 : ℕ)).factorization prime = (number ^ (3 : ℕ)).factorization prime at valuation
  rw [Nat.factorization_pow_self primeNumber, Nat.factorization_pow, Finsupp.smul_apply,
    smul_eq_mul] at valuation
  omega

/-- This sample has two actual prime prefixes. No sieve crossing can be
silently dropped when a real endpoint falls on either side of 79. -/
theorem ordinaryPilot_realPrefix {cutoff : ℝ}
    (lower : 77 ≤ cutoff) (upper : cutoff < 80) :
    ordinaryPrimePrefix ⌊cutoff⌋₊ =
      if cutoff < 79 then ordinaryPrimePrefix 73 else ordinaryPrimePrefix 79 := by
  have nonnegative : 0 ≤ cutoff := by linarith
  have floorLower : 77 ≤ ⌊cutoff⌋₊ := (Nat.le_floor_iff nonnegative).mpr lower
  have floorUpper : ⌊cutoff⌋₊ < 80 := (Nat.floor_lt nonnegative).mpr upper
  by_cases below : cutoff < 79
  · rw [if_pos below]
    have maximal : ⌊cutoff⌋₊ < 79 := (Nat.floor_lt nonnegative).mpr below
    rcases (show ⌊cutoff⌋₊ = 77 ∨ ⌊cutoff⌋₊ = 78 by omega) with eq | eq
    · rw [eq]
      exact ordinaryPrimePrefixes_77_80.1
    · rw [eq]
      exact ordinaryPrimePrefixes_77_80.2
  · rw [if_neg below]
    have minimal : 79 ≤ ⌊cutoff⌋₊ := (Nat.le_floor_iff nonnegative).mpr (le_of_not_gt below)
    rw [show ⌊cutoff⌋₊ = 79 by omega]

/-- The sum of prime densities at the larger prefix bounds both physical
prefixes. This is the condition that permits signed-character cancellation
in the ordinary numerical certificate. -/
theorem ordinaryPilot_realPrefix_primeDensity {cutoff : ℝ}
    (lower : 77 ≤ cutoff) (upper : cutoff < 80) :
    (∑ p ∈ ordinaryPrimePrefix ⌊cutoff⌋₊, (1 : ℝ) / ((p : ℝ) - 1)) < 1 := by
  rw [ordinaryPilot_realPrefix lower upper]
  have small :
      (∑ p ∈ ordinaryPrimePrefix 73, (1 : ℚ) / ((p : ℚ) - 1)) < 1 := by decide +kernel
  have large :
      (∑ p ∈ ordinaryPrimePrefix 79, (1 : ℚ) / ((p : ℚ) - 1)) < 1 := by decide +kernel
  split
  · exact_mod_cast small
  · exact_mod_cast large

#print axioms ordinaryPilot_realPrefix
#print axioms ordinaryPilot_realPrefix_primeDensity
#print axioms ordinaryPrimeCutoff_ne_prime
#print axioms ordinaryPilot_primeCutoff

end UnifiedSievePilot
