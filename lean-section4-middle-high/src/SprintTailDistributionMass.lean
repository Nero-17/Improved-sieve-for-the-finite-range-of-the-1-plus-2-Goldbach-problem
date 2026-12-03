import OrdinaryDirectedExp
import Mathlib.Tactic

namespace UnifiedSievePilot

open scoped BigOperators

def tailLastPrimeFinite := (Finset.range 252).filter (fun p => 11 ≤ p ∧ p.Prime)

def tailLastPrimeDensityProduct (lastPrime : ℕ) : ℚ :=
  ∏ p ∈ (Finset.range lastPrime).filter (fun p => 2 < p ∧ p.Prime),
    (1 - 1 / ((p : ℚ) - 1))

def tailLastPrimeHarmonicWeight (lastPrime : ℕ) : ℚ :=
  (((Finset.range (lastPrime + 1)).filter Nat.Prime).card : ℚ) - 4 -
    2 * min 1 (∑ p ∈ (Finset.range lastPrime).filter (fun p => 11 ≤ p ∧ p.Prime),
      1 / ((p : ℚ) - 1))

def tailLastPrimeLabel (lastPrime : ℕ) : ℚ :=
  (3 * 0.7397) / (0.9987 * tailLastPrimeDensityProduct lastPrime)

def tailLastPrimeLabelFloor (lastPrime : ℕ) : ℚ :=
  ((⌊tailLastPrimeLabel lastPrime * 1000⌋ : ℤ) : ℚ) / 1000

def tailLastPrimeRoundedMass (lastPrime : ℕ) : ℤ :=
  ⌈(tailLastPrimeHarmonicWeight lastPrime /
    (ordinaryRationalExp (tailLastPrimeLabelFloor lastPrime) 17 10).1) * 10 ^ 12⌉

noncomputable def tailLastPrimeCoarseMass (lastPrime : ℕ) : ℝ :=
  (tailLastPrimeHarmonicWeight lastPrime : ℝ) * Real.exp (-(tailLastPrimeLabel lastPrime : ℝ))

private theorem tailLastPrimeLabelFloor_le (lastPrime : ℕ) :
    tailLastPrimeLabelFloor lastPrime ≤ tailLastPrimeLabel lastPrime := by
  apply (div_le_iff₀ (show 0 < (1000 : ℚ) by norm_num)).mpr
  exact Int.floor_le (tailLastPrimeLabel lastPrime * 1000)

/-- The coarser one-group estimate drops the factor for the mean of the optional
child cutoff. Its cost is bounded by the unaveraged exponential. -/
theorem tail_last_prime_sample_cutoff_le {weight label draw : ℝ}
    (labelNonnegative : 0 ≤ label) (productNonnegative : 0 ≤ weight * draw)
    (denominatorPositive : 0 < 1 - weight * draw) :
    Real.exp (-(label / (1 - weight * draw))) ≤ Real.exp (-label) := by
  apply Real.exp_le_exp.mpr
  have price : label ≤ label / (1 - weight * draw) := by
    apply (le_div_iff₀ denominatorPositive).mpr
    nlinarith only [mul_nonneg labelNonnegative productNonnegative]
  exact neg_le_neg price

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem tailLastPrimeCertificate : ∀ prime : Fin 252,
    prime.val ∈ tailLastPrimeFinite →
      0 ≤ tailLastPrimeHarmonicWeight prime.val ∧
      0 ≤ tailLastPrimeLabelFloor prime.val ∧ tailLastPrimeLabelFloor prime.val ≤ 17 ∧
      0 < (ordinaryRationalExp (tailLastPrimeLabelFloor prime.val) 17 10).1 := by
  decide +kernel

private theorem tailLastPrimeCoarseMass_le {lastPrime : ℕ} (inside : lastPrime ∈ tailLastPrimeFinite) :
    tailLastPrimeCoarseMass lastPrime ≤ (tailLastPrimeRoundedMass lastPrime : ℝ) / 10 ^ 12 := by
  have below : lastPrime < 252 := Finset.mem_range.mp (Finset.mem_filter.mp inside).1
  obtain ⟨weightNonnegative, labelFloorNonnegative, labelFloorUpper, expLowerPositive⟩ :=
    tailLastPrimeCertificate ⟨lastPrime, below⟩ inside
  simp only [Fin.val_mk] at weightNonnegative labelFloorNonnegative labelFloorUpper expLowerPositive
  have expLower := (ordinaryRationalExp_sound (scale := 17) (terms := 10)
    labelFloorNonnegative labelFloorUpper (by decide) (by decide)).1
  have price := one_div_le_one_div_of_le (show (0 : ℝ) <
    ((ordinaryRationalExp (tailLastPrimeLabelFloor lastPrime) 17 10).1 : ℝ) by exact_mod_cast expLowerPositive)
    (expLower.trans (Real.exp_le_exp.mpr (show (tailLastPrimeLabelFloor lastPrime : ℝ) ≤
      (tailLastPrimeLabel lastPrime : ℝ) by exact_mod_cast tailLastPrimeLabelFloor_le lastPrime)))
  have weightNonnegativeReal : 0 ≤ (tailLastPrimeHarmonicWeight lastPrime : ℝ) := by
    exact_mod_cast weightNonnegative
  unfold tailLastPrimeCoarseMass
  rw [Real.exp_neg, ← one_div]
  refine (mul_le_mul_of_nonneg_left price weightNonnegativeReal).trans ?_
  have rounding : (tailLastPrimeHarmonicWeight lastPrime /
      (ordinaryRationalExp (tailLastPrimeLabelFloor lastPrime) 17 10).1) * 10 ^ 12 ≤
      (tailLastPrimeRoundedMass lastPrime : ℚ) := Int.le_ceil _
  have scaled := (le_div_iff₀ (show 0 < (10 : ℚ) ^ 12 by positivity)).mpr rounding
  have scaledReal : ((tailLastPrimeHarmonicWeight lastPrime /
      (ordinaryRationalExp (tailLastPrimeLabelFloor lastPrime) 17 10).1 : ℚ) : ℝ) ≤
      ((((tailLastPrimeRoundedMass lastPrime : ℚ) / 10 ^ 12) : ℚ) : ℝ) := by exact_mod_cast scaled
  push_cast at scaledReal
  simpa only [mul_one_div] using scaledReal

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
/-- Upward-rounded terms for the entire 11 through 251 block. -/
theorem tailLastPrimeCoarseMass_total :
    (∑ p ∈ tailLastPrimeFinite, tailLastPrimeCoarseMass p) ≤ 0.00391 := by
  have tableCheck : (∑ p ∈ tailLastPrimeFinite, tailLastPrimeRoundedMass p) ≤ (3910000000 : ℤ) := by
    decide +kernel
  calc
    _ ≤ ∑ p ∈ tailLastPrimeFinite, (tailLastPrimeRoundedMass p : ℝ) / 10 ^ 12 :=
      Finset.sum_le_sum (fun _ inside => tailLastPrimeCoarseMass_le inside)
    _ ≤ _ := by
      rw [← Finset.sum_div]
      have realCheck : ((∑ p ∈ tailLastPrimeFinite, tailLastPrimeRoundedMass p : ℤ) : ℝ) ≤ 3910000000 :=
        by exact_mod_cast tableCheck
      push_cast at realCheck
      linarith only [realCheck]

end UnifiedSievePilot

#print axioms UnifiedSievePilot.tail_last_prime_sample_cutoff_le
#print axioms UnifiedSievePilot.tailLastPrimeCoarseMass_total
