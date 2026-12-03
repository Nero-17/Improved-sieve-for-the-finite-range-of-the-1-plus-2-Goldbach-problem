import ChenSections.MiddleRevisedCentralSelbergG7Finite
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace ChenSections.MiddleRevised

open Finset Real

noncomputable section

/-- The nonconstant part of the absolute Euler factor in the harmonic error. -/
def upperSwitchSelbergG7ErrorTerm (p : ℕ) : ℝ :=
  (1 / ((p : ℝ) * ((p : ℝ) - 2))) * (2 * (p : ℝ) ^ (2 / 5 : ℝ) + (p : ℝ) ^ (4 / 5 : ℝ))

theorem upperSwitchSelbergG7ErrorTerm_nonneg {p : ℕ} (above : 7 < p) :
    0 ≤ upperSwitchSelbergG7ErrorTerm p := by
  have castAbove : (7 : ℝ) < p := by exact_mod_cast above
  have denominator : 0 ≤ (p : ℝ) * ((p : ℝ) - 2) :=
    mul_nonneg (Nat.cast_nonneg _) (by linarith)
  unfold upperSwitchSelbergG7ErrorTerm
  exact mul_nonneg (one_div_nonneg.mpr denominator) (by positivity)

/-- The small primes used in the explicit Euler error sum. -/
def upperSwitchSelbergG7ErrorHeadPrimes : Finset ℕ := (Icc 8 179).filter Nat.Prime

private def rootNumerator : ℕ → ℕ
  | 11 => 1616
  | 13 => 1671
  | 17 => 1763
  | 19 => 1802
  | 23 => 1873
  | 29 => 1962
  | 31 => 1988
  | 37 => 2059
  | 41 => 2102
  | 43 => 2122
  | 47 => 2160
  | 53 => 2213
  | 59 => 2261
  | 61 => 2276
  | 67 => 2319
  | 71 => 2346
  | 73 => 2359
  | 79 => 2397
  | 83 => 2421
  | 89 => 2455
  | 97 => 2497
  | 101 => 2517
  | 103 => 2527
  | 107 => 2547
  | 109 => 2556
  | 113 => 2575
  | 127 => 2635
  | 131 => 2652
  | 137 => 2676
  | 139 => 2683
  | 149 => 2721
  | 151 => 2728
  | 157 => 2750
  | 163 => 2770
  | 167 => 2784
  | 173 => 2803
  | 179 => 2823
  | _ => 0

private def scaledTermBound (p : ℕ) : ℕ :=
  (2 * 10^6 * (rootNumerator p)^2 + (rootNumerator p)^4 +
    p * (p - 2) * 10^6 - 1) / (p * (p - 2) * 10^6)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem headCertificate :
    ∀ p ∈ upperSwitchSelbergG7ErrorHeadPrimes,
      p * 1000^5 ≤ (rootNumerator p)^5 ∧
      2 * 10^6 * (rootNumerator p)^2 + (rootNumerator p)^4 ≤
        scaledTermBound p * (p * (p - 2) * 10^6) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem headCertificate_sum :
    (∑ p ∈ upperSwitchSelbergG7ErrorHeadPrimes, scaledTermBound p) ≤ 639287 := by
  decide +kernel

private theorem headErrorTerm_le {p : ℕ} (member : p ∈ upperSwitchSelbergG7ErrorHeadPrimes) :
    upperSwitchSelbergG7ErrorTerm p ≤ (scaledTermBound p : ℝ) / 10^6 := by
  obtain ⟨rootBoundNatural, costBoundNatural⟩ := headCertificate p member
  have above : 8 ≤ p := (mem_Icc.mp (mem_filter.mp member).1).1
  have twoLe : 2 ≤ p := by omega
  have aboveCast : (8 : ℝ) ≤ p := by exact_mod_cast above
  have denominatorPositive : 0 < (p : ℝ) * ((p : ℝ) - 2) :=
    mul_pos (by linarith) (by linarith)
  have rootPower : ((p : ℝ) ^ (1 / 5 : ℝ)) ^ (5 : ℕ) = (p : ℝ) := by
    rw [← rpow_natCast, ← rpow_mul (Nat.cast_nonneg p)]
    norm_num
  have rootBoundCast : (p : ℝ) * (1000 : ℝ)^5 ≤ ((rootNumerator p : ℕ) : ℝ)^5 := by
    exact_mod_cast rootBoundNatural
  have rootBound : (p : ℝ) ^ (1 / 5 : ℝ) ≤ (rootNumerator p : ℝ) / 1000 := by
    apply (pow_le_pow_iff_left₀ (rpow_nonneg (Nat.cast_nonneg p) (1 / 5))
      (div_nonneg (Nat.cast_nonneg (rootNumerator p)) (by norm_num)) (by decide : (5 : ℕ) ≠ 0)).mp
    rw [rootPower, div_pow]
    exact (le_div_iff₀ (by norm_num)).mpr rootBoundCast
  have powers (power : ℕ) :
      (p : ℝ) ^ ((1 / 5 : ℝ) * (power : ℝ)) = ((p : ℝ) ^ (1 / 5 : ℝ)) ^ power := by
    rw [rpow_mul (Nat.cast_nonneg p), rpow_natCast]
  have squareBound : (p : ℝ) ^ (2 / 5 : ℝ) ≤ ((rootNumerator p : ℝ) / 1000)^2 := by
    rw [show (2 / 5 : ℝ) = (1 / 5) * ((2 : ℕ) : ℝ) by norm_num, powers]
    exact pow_le_pow_left₀ (by positivity) rootBound 2
  have fourthBound : (p : ℝ) ^ (4 / 5 : ℝ) ≤ ((rootNumerator p : ℝ) / 1000)^4 := by
    rw [show (4 / 5 : ℝ) = (1 / 5) * ((4 : ℕ) : ℝ) by norm_num, powers]
    exact pow_le_pow_left₀ (by positivity) rootBound 4
  have castBound := (Nat.cast_le (α := ℝ)).mpr costBoundNatural
  push_cast [Nat.cast_sub twoLe] at castBound
  have scaledPositive : 0 < (p : ℝ) * ((p : ℝ) - 2) * 10^6 :=
    mul_pos denominatorPositive (by norm_num)
  unfold upperSwitchSelbergG7ErrorTerm
  calc
    _ ≤ (1 / ((p : ℝ) * ((p : ℝ) - 2))) *
        (2 * ((rootNumerator p : ℝ) / 1000)^2 + ((rootNumerator p : ℝ) / 1000)^4) :=
      mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_left squareBound (by norm_num)) fourthBound)
        (one_div_nonneg.mpr denominatorPositive.le)
    _ = ((2 * 10^6 * (rootNumerator p : ℝ)^2 + (rootNumerator p : ℝ)^4) /
        ((p : ℝ) * ((p : ℝ) - 2) * 10^6)) / 10^6 := by
      field_simp [denominatorPositive.ne', scaledPositive.ne']
      ring
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ (by norm_num)
      apply (div_le_iff₀ scaledPositive).mpr
      norm_num
      exact castBound

/-- Directed integer arithmetic bounds the 37 actual primes through 179. -/
theorem upperSwitchSelbergG7_errorHead_le :
    (∑ p ∈ upperSwitchSelbergG7ErrorHeadPrimes, upperSwitchSelbergG7ErrorTerm p) ≤ 0.639287 := by
  calc
    _ ≤ ∑ p ∈ upperSwitchSelbergG7ErrorHeadPrimes, (scaledTermBound p : ℝ) / 10^6 :=
      sum_le_sum fun _ member => headErrorTerm_le member
    _ ≤ _ := by
      rw [← sum_div, ← Nat.cast_sum]
      apply (div_le_iff₀ (by norm_num)).mpr
      rw [show (0.639287 : ℝ) * 10^6 = (639287 : ℝ) by norm_num]
      exact (Nat.cast_le (α := ℝ)).mpr headCertificate_sum

#print axioms upperSwitchSelbergG7_errorHead_le

end

end ChenSections.MiddleRevised
