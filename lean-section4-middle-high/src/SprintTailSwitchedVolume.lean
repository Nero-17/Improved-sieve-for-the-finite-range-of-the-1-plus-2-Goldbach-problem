import SprintTailSwitchedVirtual
import OrdinaryDirectedExp
import OrdinaryPrefix
import ChenSections.EulerGamma
import ChenSections.IntegratedZetaPerronFormula
import ChenSections.UpperErrorMertensPowers
import ChenSections.UpperErrorMertensLimit

namespace UnifiedSievePilot

open Finset Real ChenSections UpperProduct UpperSupportProof
open scoped BigOperators

noncomputable section

private theorem sprintTailFactorial_exponentLower (power : ℕ) :
    (5 / 2 : ℝ)^power ≤ exp (power : ℝ) := by
  have base : (5 / 2 : ℝ) ≤ exp 1 := by
    have series := sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 1 by norm_num) 3
    norm_num [Finset.sum_range_succ, Nat.factorial] at series ⊢
    exact_mod_cast series
  have bound := pow_le_pow_left₀ (by norm_num : 0 ≤ (5 / 2 : ℝ)) base power
  rwa [← exp_nat_mul, mul_one] at bound

private theorem sprintTail_mertens_cutoff_sets {cutoff : ℝ} (greater : 1 < cutoff) :
    integerInterval 1 cutoff = Ioc 0 (⌈cutoff⌉₊ - 1) ∧
      primesBelow cutoff = (Icc 1 (⌈cutoff⌉₊ - 1)).filter Nat.Prime := by
  have ceiling : 0 < ⌈cutoff⌉₊ := Nat.ceil_pos.mpr (by linarith only [greater])
  constructor
  · ext n
    simp only [mem_integerInterval, mem_Ioc, ← Nat.lt_ceil]
    constructor
    · rintro ⟨left, right⟩
      exact ⟨by exact_mod_cast left, by omega⟩
    · rintro ⟨left, right⟩
      exact ⟨by exact_mod_cast left, by omega⟩
  · ext p
    simp only [mem_primesBelow, mem_filter, mem_Icc, ← Nat.lt_ceil]
    constructor
    · rintro ⟨prime, upper⟩
      exact ⟨⟨prime.one_le, by omega⟩, prime⟩
    · rintro ⟨⟨_, upper⟩, prime⟩
      exact ⟨prime, by omega⟩

/-- The tail Mertens estimate at the precision used in the switched normalization. -/
theorem sprintTailSwitched_mertensProduct_lower (psiBound : IntegratedPsiBound) {cutoff : ℝ}
    (cutoffPositive : 0 < cutoff) (cutoffLog : 26 ≤ log cutoff) :
    exp (-eulerMascheroniConstant) * (1 - 0.000222) / log cutoff ≤ ∏ p ∈ primesBelow cutoff, mertensFactor p := by
  have cutoffLarge : (20000000000 : ℝ) ≤ cutoff := by
    rw [← exp_log cutoffPositive]
    exact (by norm_num : (20000000000 : ℝ) ≤ (5 / 2 : ℝ)^26).trans
      ((sprintTailFactorial_exponentLower 26).trans (exp_le_exp.mpr (by exact_mod_cast cutoffLog)))
  have logPositive : 0 < log cutoff := by linarith only [cutoffLog]
  let endIndex := ⌈cutoff⌉₊ - 1
  have ceilingLower : 10000000000 + 1 ≤ ⌈cutoff⌉₊ := by
    have lifted := Nat.le_ceil cutoff
    exact_mod_cast (show (10000000000 : ℝ) + 1 ≤ ⌈cutoff⌉₊ by linarith only [lifted, cutoffLarge])
  have endIndexLower : 10000000000 ≤ endIndex := by dsimp [endIndex]; omega
  have rootLarge : (100000 : ℝ) ≤ Nat.sqrt endIndex := by
    exact_mod_cast (show (100000 : ℕ) ≤ endIndex.sqrt from Nat.le_sqrt.mpr (by nlinarith only [endIndexLower]))
  have rootPrice : 3 / (Nat.sqrt endIndex : ℝ) ≤ 0.00003 :=
    (div_le_iff₀ (by linarith only [rootLarge])).mpr (by linarith only [rootLarge])
  have expLower := (ordinaryRationalExp_sound (argument := (6.5 : ℚ)) (scale := 8) (terms := 8)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
  norm_num [ordinaryRationalExp, Finset.sum_range_succ, Nat.factorial] at expLower
  have expSixHalf : (625 : ℝ) ≤ exp 6.5 := by linarith only [expLower]
  have quarter : cutoff^(-1 / 4 : ℝ) ≤ 0.0016 := by
    rw [rpow_def_of_pos cutoffPositive, show log cutoff * (-1 / 4) = -(log cutoff / 4) by ring,
      exp_neg, ← one_div]
    have lower := expSixHalf.trans (exp_le_exp.mpr (show (6.5 : ℝ) ≤ log cutoff / 4 by linarith only [cutoffLog]))
    exact (div_le_iff₀ (exp_pos _)).mpr (by linarith only [lower])
  have analyticPrice : 2 * cutoff^(-1 / 4 : ℝ) / log cutoff ≤ 0.000124 :=
    (div_le_iff₀ logPositive).mpr (by linarith only [cutoffLog, quarter])
  obtain ⟨integers, primes⟩ := sprintTail_mertens_cutoff_sets (show 1 < cutoff by linarith only [cutoffLarge])
  let logs := ∑ p ∈ primesBelow cutoff, log ((p : ℝ) / ((p : ℝ) - 1))
  have powers : |logs - weightedMangoldt 1 cutoff| ≤ 3 / (Nat.sqrt endIndex : ℝ) := by
    unfold logs weightedMangoldt
    rw [integers, primes]
    exact UpperErrorMertensPowers.prime_power_remainder endIndex (by omega)
  have analytic := UpperErrorMertensLimit.mangoldt_from_integratedPsi psiBound
    (show (23 : ℝ) ≤ cutoff by linarith only [cutoffLarge])
  have logBound : logs ≤ eulerMascheroniConstant + log (log cutoff) + 0.00016 := by
    have hpow := (abs_le.mp (powers.trans rootPrice)).2
    have hpsi := (abs_le.mp (analytic.trans analyticPrice)).2
    linarith only [hpow, hpsi]
  have identity : exp (-logs) = ∏ p ∈ primesBelow cutoff, mertensFactor p := by
    unfold logs
    rw [← sum_neg_distrib, Real.exp_sum]
    apply prod_congr rfl
    intro p member
    have prime := (mem_primesBelow.mp member).1
    have positive : (1 : ℝ) < p := by exact_mod_cast prime.one_lt
    rw [exp_neg, exp_log (div_pos (by linarith) (by linarith))]
    unfold mertensFactor
    field_simp
  rw [← identity]
  calc
    _ ≤ (exp (-eulerMascheroniConstant) * exp (-(0.00016 : ℝ))) / log cutoff :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (by linarith only [add_one_le_exp (-(0.00016 : ℝ))]) (exp_pos _).le) logPositive.le
    _ = exp (-(eulerMascheroniConstant + log (log cutoff) + 0.00016)) := by
      rw [← exp_add, show -(eulerMascheroniConstant + log (log cutoff) + 0.00016) =
        (-eulerMascheroniConstant - 0.00016) - log (log cutoff) by ring, exp_sub, exp_log logPositive]
      ring
    _ ≤ _ := exp_le_exp.mpr (neg_le_neg logBound)

theorem sprintTailSwitched_allActiveVolume_lower [GeneralizedRiemannHypothesis] {N : ℕ}
    (lengthLower : 280 ≤ log (N : ℝ)) :
    2 * exp (-eulerMascheroniConstant) * infiniteTwinProduct * (1 - 0.000222) /
      ((3 / 32) * log (N : ℝ)) ≤ (5 / 16) * switchedAllActiveTailVolume N := by
  let cutoff := exp ((3 / 32) * log (N : ℝ))
  have lengthPositive : 0 < log (N : ℝ) := by linarith only [lengthLower]
  have positive : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at lengthPositive)
  have cutoffPositive : 0 < cutoff := exp_pos _
  have cutoffLog : 26 ≤ log cutoff := by dsimp [cutoff]; rw [log_exp]; linarith only [lengthLower]
  have cutoffTwo : (2 : ℝ) < cutoff := by linarith [log_le_sub_one_of_pos cutoffPositive]
  have logPositive : 0 < log cutoff := by linarith only [cutoffLog]
  have mertens := sprintTailSwitched_mertensProduct_lower IntegratedZetaPerron.integrated_psi_bound cutoffPositive cutoffLog
  have oddTwo : 2 ∉ oddPrimesBelow cutoff := by simp [oddPrimesBelow]
  have allPrimes : primesBelow cutoff = insert 2 (oddPrimesBelow cutoff) := by
    ext p
    simp only [oddPrimesBelow, mem_insert, mem_filter, mem_primesBelow]
    constructor
    · rintro ⟨prime, bound⟩
      rcases eq_or_lt_of_le prime.two_le with equal | above
      · exact Or.inl equal.symm
      · exact Or.inr ⟨⟨prime, bound⟩, above⟩
    · rintro (rfl | ⟨member, _⟩)
      · exact ⟨by decide, cutoffTwo⟩
      · exact member
  have oddMertens : (∏ p ∈ oddPrimesBelow cutoff, mertensFactor p) =
      2 * ∏ p ∈ primesBelow cutoff, mertensFactor p := by
    rw [allPrimes, prod_insert oddTwo]
    norm_num [mertensFactor]
    ring
  have twin : infiniteTwinProduct ≤ finiteTwinProduct cutoff :=
    (one_le_div Manuscript.oddPrime_product_pos).mp (twinProduct_ratio cutoff cutoffTwo).1
  have fromStrict : ((Icc 3 ⌊cutoff⌋₊).filter Nat.Prime) = oddPrimesBelow cutoff := by
    ext p
    simp only [mem_filter, mem_Icc, oddPrimesBelow, mem_primesBelow]
    constructor
    · rintro ⟨⟨lower, upper⟩, prime⟩
      have order := (Nat.le_floor_iff cutoffPositive.le).mp upper
      exact ⟨⟨prime, lt_of_le_of_ne order (Ne.symm (ordinaryPrimeCutoff_ne_prime positive prime))⟩, lower⟩
    · rintro ⟨⟨prime, order⟩, lower⟩
      exact ⟨⟨lower, (Nat.le_floor_iff cutoffPositive.le).mpr order.le⟩, prime⟩
  have oddBound :
      2 * exp (-eulerMascheroniConstant) * infiniteTwinProduct * (1 - 0.000222) / log cutoff ≤
        ∏ p ∈ oddPrimesBelow cutoff, sieveFactor p := by
    have product : (∏ p ∈ oddPrimesBelow cutoff, sieveFactor p) =
        (∏ p ∈ oddPrimesBelow cutoff, mertensFactor p) * finiteTwinProduct cutoff := by
      unfold finiteTwinProduct
      rw [← prod_mul_distrib]
      exact prod_congr rfl fun p member => sieveFactor_eq (mem_filter.mp member).2
    have lower : 2 * (exp (-eulerMascheroniConstant) * (1 - 0.000222) / log cutoff) ≤
        ∏ p ∈ oddPrimesBelow cutoff, mertensFactor p := by
      rw [oddMertens]
      exact mul_le_mul_of_nonneg_left mertens (by norm_num)
    have lowerNonneg : 0 ≤ 2 * (exp (-eulerMascheroniConstant) * (1 - 0.000222) / log cutoff) := by positivity
    rw [product]
    convert mul_le_mul lower twin Manuscript.oddPrime_product_pos.le (lowerNonneg.trans lower) using 1
    ring
  have product :
      sprintTailSwitchedAllOddVolume N = ∏ p ∈ oddPrimesBelow cutoff, sieveFactor p := by
    have sameIndices : (range (⌊cutoff⌋₊ + 1)).filter (fun p => 2 < p ∧ p.Prime) =
        (Icc 3 ⌊cutoff⌋₊).filter Nat.Prime := by
      ext p
      simp only [mem_filter, mem_range, Nat.lt_succ_iff, mem_Icc]
      constructor
      · rintro ⟨below, above, prime⟩
        exact ⟨⟨above, below⟩, prime⟩
      · rintro ⟨⟨above, below⟩, prime⟩
        exact ⟨below, above, prime⟩
    unfold sprintTailSwitchedAllOddVolume
    change (∏ p ∈ (range (⌊cutoff⌋₊ + 1)).filter (fun p => 2 < p ∧ p.Prime), switchedVirtualSurvival p) = _
    rw [sameIndices, fromStrict]
    rfl
  have cutoffSeven : (7 : ℝ) ≤ cutoff := by
    linarith only [cutoffLog, log_le_sub_one_of_pos cutoffPositive]
  rw [← sprintTailSwitched_allOddVolume_eq (N := N) cutoffSeven, product]
  simpa only [show log cutoff = (3 / 32) * log (N : ℝ) from log_exp _] using oddBound

#print axioms sprintTailSwitched_allActiveVolume_lower

end

end UnifiedSievePilot
