import SprintTailDistributionMertensUpper
import SprintTailBaseLabels

namespace UnifiedSievePilot

open Finset Real ChenSections UpperProduct
open scoped BigOperators

noncomputable section

set_option linter.concreteInstances false

theorem tail_oddPrime_volumeBefore_eq_mertensTwin {endpoint : ℝ} (large : 2 < endpoint) :
    ordinaryPrimeVolumeBefore endpoint =
      (2 * ∏ p ∈ primesBelow endpoint, mertensFactor p) * finiteTwinProduct endpoint := by
  have sets : (range (⌈endpoint⌉₊ + 1)).filter
      (fun p : ℕ => 2 < p ∧ p.Prime ∧ (p : ℝ) < endpoint) = oddPrimesBelow endpoint := by
    ext p
    simp only [mem_filter, mem_range, oddPrimesBelow, mem_primesBelow]
    constructor
    · rintro ⟨_, odd, prime, below⟩
      exact ⟨⟨prime, below⟩, odd⟩
    · rintro ⟨⟨prime, below⟩, odd⟩
      exact ⟨by have h := Nat.lt_ceil.mpr below; omega, odd, prime, below⟩
  have twoOutside : 2 ∉ oddPrimesBelow endpoint := by simp [oddPrimesBelow]
  have principalSet : primesBelow endpoint = insert 2 (oddPrimesBelow endpoint) := by
    ext p
    simp only [oddPrimesBelow, mem_insert, mem_filter, mem_primesBelow]
    constructor
    · rintro ⟨prime, below⟩
      rcases eq_or_lt_of_le prime.two_le with equal | above
      · exact Or.inl equal.symm
      · exact Or.inr ⟨⟨prime, below⟩, above⟩
    · rintro (rfl | ⟨member, _⟩)
      · exact ⟨by decide, large⟩
      · exact member
  have oddMertens : (∏ p ∈ oddPrimesBelow endpoint, mertensFactor p) =
      2 * ∏ p ∈ primesBelow endpoint, mertensFactor p := by
    rw [principalSet, prod_insert twoOutside]
    norm_num [mertensFactor]
    ring
  unfold ordinaryPrimeVolumeBefore
  rw [sets, ← oddMertens, finiteTwinProduct, ← prod_mul_distrib]
  exact prod_congr rfl fun p member => sieveFactor_eq (mem_filter.mp member).2

/-- The verified strict discrepancy estimate supplies a uniform logarithmic
lower bound on the actual sampled labels for large sieving primes. -/
theorem tail_actual_log_label_ge_large [GeneralizedRiemannHypothesis] {N prime : ℕ}
    (tail : 280 ≤ log (N : ℝ)) (primeLarge : 4559 ≤ prime)
    (sample : ℕ → ℝ) (sampleLower : 0 ≤ sample prime) (sampleUpper : sample prime ≤ 1) :
    0.9986 * log (prime : ℝ) ≤ ordinaryPhysicalLabel (log (N : ℝ)) sample prime := by
  have primeReal : (4559 : ℝ) ≤ prime := by exact_mod_cast primeLarge
  have cutoffPositive : 0 < (3 / 32 : ℝ) * log (N : ℝ) := by linarith only [tail]
  have factorPositive := Manuscript.oddPrime_product_pos
  have strongerTwin : finiteTwinProduct (prime : ℝ) ≤ 1.00022 * infiniteTwinProduct := by
    have base := (div_le_iff₀ factorPositive).mp (twinProduct_ratio (prime : ℝ) (by linarith only [primeReal])).2
    refine base.trans (mul_le_mul_of_nonneg_right ?_ factorPositive.le)
    have reciprocal : 1 / ((prime : ℝ) - 2) ≤ 0.00022 := by
      apply (div_le_iff₀ (show 0 < (prime : ℝ) - 2 by linarith only [primeReal])).mpr
      linarith only [primeReal]
    linarith only [reciprocal]
  have exponential : exp (0.00089 : ℝ) ≤ 1.00090 := by
    have enclosure := ordinaryRationalExp_sound (argument := 0.00089) (scale := 1) (terms := 6)
      (by norm_num) (by norm_num) (by decide) (by decide)
    exact enclosure.2.trans (Rat.cast_le.mpr (by decide +kernel))
  have before := tail_mertens_primeProduct_times_log_upper primeLarge
  have productNonnegative : 0 ≤ exp (-eulerMascheroniConstant) * infiniteTwinProduct :=
    mul_nonneg (exp_pos _).le factorPositive.le
  have finiteTwinNonnegative : 0 ≤ finiteTwinProduct (prime : ℝ) :=
    factorPositive.le.trans ((one_le_div factorPositive).mp (twinProduct_ratio (prime : ℝ) (by linarith only [primeReal])).1)
  have actualVolume := sprintTailSwitched_allActiveVolume_lower tail
  have NPositive : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at tail)
  have cutoffSeven : (7 : ℝ) ≤ exp ((3 / 32) * log (N : ℝ)) := by
    linarith only [tail, add_one_le_exp ((3 / 32) * log (N : ℝ))]
  rw [← sprintTailSwitched_allOddVolume_eq (N := N) cutoffSeven,
    ← sprintTailOrdinaryPrimeVolume_eq_allOdd NPositive] at actualVolume
  have actualNumerator := (div_le_iff₀ cutoffPositive).mp actualVolume
  apply sprintTail_label_ge_log_of_volume_ratio sample (by omega) (by norm_num) sampleLower sampleUpper
  rw [tail_oddPrime_volumeBefore_eq_mertensTwin (by linarith only [primeReal])]
  calc
    _ = (0.9986 * 2) * ((log (prime : ℝ) * ∏ p ∈ primesBelow (prime : ℝ), mertensFactor p) *
          finiteTwinProduct (prime : ℝ)) := by ring
    _ ≤ (0.9986 * 2) * ((exp (-eulerMascheroniConstant) * exp 0.00089) *
          (1.00022 * infiniteTwinProduct)) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact mul_le_mul before strongerTwin finiteTwinNonnegative (by positivity)
    _ ≤ (0.9986 * 2 * 1.00090 * 1.00022) * (exp (-eulerMascheroniConstant) * infiniteTwinProduct) := by
      have bound := mul_le_mul_of_nonneg_left exponential (mul_nonneg
        (by norm_num : (0 : ℝ) ≤ 0.9986 * 2 * 1.00022) productNonnegative)
      convert bound using 1 <;> ring
    _ ≤ 2 * exp (-eulerMascheroniConstant) * infiniteTwinProduct * (1 - 0.000222) := by
      convert mul_le_mul_of_nonneg_right (show (0.9986 * 2 * 1.00090 * 1.00022 : ℝ) ≤
        2 * (1 - 0.000222) by norm_num) productNonnegative using 1 <;> ring
    _ ≤ _ := by simpa only [mul_comm] using actualNumerator

#print axioms tail_actual_log_label_ge_large

end
end UnifiedSievePilot
