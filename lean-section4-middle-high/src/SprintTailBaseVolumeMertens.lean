import SprintTailBaseVolumeTransfer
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

/-- A loose, auditable Mertens lower bound suffices for the upper-range
restoration. The integrated ψ bound supplies the only analytic input. -/
theorem sprintTail_mertensProduct_lower (psiBound : IntegratedPsiBound) {cutoff : ℝ}
    (cutoffPositive : 0 < cutoff) (cutoffLog : 26 ≤ log cutoff) :
    1 / (1.8 * log cutoff) ≤ ∏ p ∈ primesBelow cutoff, mertensFactor p := by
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
  have quarter : cutoff^(-1 / 4 : ℝ) ≤ 0.01 := by
    rw [rpow_def_of_pos cutoffPositive, show log cutoff * (-1 / 4) = -(log cutoff / 4) by ring,
      exp_neg, ← one_div]
    have lower : (100 : ℝ) ≤ exp (log cutoff / 4) := by
      exact (by norm_num : (100 : ℝ) ≤ (5 / 2 : ℝ)^6).trans
        ((sprintTailFactorial_exponentLower 6).trans
          (exp_le_exp.mpr (by norm_num; linarith only [cutoffLog])))
    exact (div_le_iff₀ (exp_pos _)).mpr (by linarith only [lower])
  have analyticPrice : 2 * cutoff^(-1 / 4 : ℝ) / log cutoff ≤ 0.00077 :=
    (div_le_iff₀ logPositive).mpr (by linarith only [cutoffLog, quarter])
  obtain ⟨integers, primes⟩ := sprintTail_mertens_cutoff_sets (show 1 < cutoff by linarith only [cutoffLarge])
  let logs := ∑ p ∈ primesBelow cutoff, log ((p : ℝ) / ((p : ℝ) - 1))
  have powers : |logs - weightedMangoldt 1 cutoff| ≤ 3 / (Nat.sqrt endIndex : ℝ) := by
    unfold logs weightedMangoldt
    rw [integers, primes]
    exact UpperErrorMertensPowers.prime_power_remainder endIndex (by omega)
  have analytic := UpperErrorMertensLimit.mangoldt_from_integratedPsi psiBound
    (show (23 : ℝ) ≤ cutoff by linarith only [cutoffLarge])
  have logBound : logs ≤ eulerMascheroniConstant + log (log cutoff) + 0.001 := by
    have hpow := (abs_le.mp (powers.trans rootPrice)).2
    have hpsi := (abs_le.mp (analytic.trans analyticPrice)).2
    linarith only [hpow, hpsi]
  have expFee : exp 0.001 ≤ (1.002 : ℝ) := by
    have enclosure := ordinaryRationalExp_sound (argument := 0.001) (scale := 1) (terms := 4)
      (by norm_num) (by norm_num) (by decide) (by decide)
    have rounded : ((ordinaryRationalExp 0.001 1 4).2 : ℝ) ≤ (1.002 : ℝ) :=
      Rat.cast_le.mpr (by decide +kernel)
    exact enclosure.2.trans rounded
  have expBound : exp logs ≤ 1.8 * log cutoff := by
    calc
      _ ≤ exp (eulerMascheroniConstant + log (log cutoff) + 0.001) := exp_le_exp.mpr logBound
      _ = (exp eulerMascheroniConstant * exp 0.001) * log cutoff := by
        rw [exp_add, exp_add, exp_log logPositive]
        ring
      _ ≤ (1.78108 * 1.002) * log cutoff := mul_le_mul_of_nonneg_right
        (mul_le_mul EulerGamma.exp_gamma_bounds.2.le expFee (exp_pos _).le (by norm_num)) logPositive.le
      _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) logPositive.le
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
  rw [← identity, exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (exp_pos _) expBound

private theorem sprintTail_mertens_twinLower : (0.632 : ℝ) ≤ infiniteTwinProduct := by
  have primes : oddPrimesBelow 19 = ({3, 5, 7, 11, 13, 17} : Finset ℕ) := by
    unfold oddPrimesBelow primesBelow
    rw [show ⌈(19 : ℝ)⌉₊ = (19 : ℕ) by norm_num]
    decide +kernel
  have finite : (0.6694 : ℝ) ≤ finiteTwinProduct 19 := by
    unfold finiteTwinProduct
    rw [primes]
    norm_num [twinFactor, Finset.prod_insert, Finset.prod_singleton]
  have transferred := (div_le_iff₀ Manuscript.oddPrime_product_pos).mp
    ((twinProduct_ratio 19 (by norm_num)).2)
  rw [show (1 + 1 / ((19 : ℝ) - 2)) = 18 / 17 by norm_num] at transferred
  have lower : (0.6694 : ℝ) / (18 / 17) ≤ infiniteTwinProduct := by
    apply (div_le_iff₀ (by norm_num)).mpr
    rw [mul_comm]
    exact finite.trans transferred
  exact (by norm_num : (0.632 : ℝ) ≤ 0.6694 / (18 / 17)).trans lower

/-- Physical sieve volume with the wide ordinary cutoff and no finite ledger port. -/
theorem sprintTailBase_volumeLowerMertens_GRH [GeneralizedRiemannHypothesis] {N : ℕ}
    (lengthLower : 280 ≤ log (N : ℝ)) :
    ((N : ℝ) / 6) * (0.70 / ((3 / 32) * log (N : ℝ))) ≤ sieveScale N := by
  let cutoff := exp ((3 / 32) * log (N : ℝ))
  have lengthPositive : 0 < log (N : ℝ) := by linarith only [lengthLower]
  have positive : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at lengthPositive)
  have cutoffPositive : 0 < cutoff := exp_pos _
  have cutoffLog : 26 ≤ log cutoff := by dsimp [cutoff]; rw [log_exp]; linarith only [lengthLower]
  have cutoffTwo : (2 : ℝ) < cutoff := by linarith [log_le_sub_one_of_pos cutoffPositive]
  have logPositive : 0 < log cutoff := by linarith only [cutoffLog]
  have mertens := sprintTail_mertensProduct_lower IntegratedZetaPerron.integrated_psi_bound cutoffPositive cutoffLog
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
  have twin : (0.632 : ℝ) ≤ finiteTwinProduct cutoff := by
    have ratio := (one_le_div Manuscript.oddPrime_product_pos).mp (twinProduct_ratio cutoff cutoffTwo).1
    exact sprintTail_mertens_twinLower.trans ratio
  have fromStrict : ((Icc 3 ⌊cutoff⌋₊).filter Nat.Prime) = oddPrimesBelow cutoff := by
    ext p
    simp only [mem_filter, mem_Icc, oddPrimesBelow, mem_primesBelow]
    constructor
    · rintro ⟨⟨lower, upper⟩, prime⟩
      have order := (Nat.le_floor_iff cutoffPositive.le).mp upper
      exact ⟨⟨prime, lt_of_le_of_ne order (Ne.symm (ordinaryPrimeCutoff_ne_prime positive prime))⟩, lower⟩
    · rintro ⟨⟨prime, order⟩, lower⟩
      exact ⟨⟨lower, (Nat.le_floor_iff cutoffPositive.le).mpr order.le⟩, prime⟩
  have oddBound : (0.70 : ℝ) ≤ log cutoff * ∏ p ∈ oddPrimesBelow cutoff, sieveFactor p := by
    have product : (∏ p ∈ oddPrimesBelow cutoff, sieveFactor p) =
        (∏ p ∈ oddPrimesBelow cutoff, mertensFactor p) * finiteTwinProduct cutoff := by
      unfold finiteTwinProduct
      rw [← prod_mul_distrib]
      exact prod_congr rfl fun p member => sieveFactor_eq (mem_filter.mp member).2
    have hlower : 2 * (1 / (1.8 * log cutoff)) ≤ ∏ p ∈ oddPrimesBelow cutoff, mertensFactor p := by
      rw [oddMertens]
      exact mul_le_mul_of_nonneg_left mertens (by norm_num)
    have pNonneg : 0 ≤ ∏ p ∈ oddPrimesBelow cutoff, mertensFactor p :=
      (by positivity : 0 ≤ 2 * (1 / (1.8 * log cutoff))).trans hlower
    have payment := mul_le_mul_of_nonneg_left
      (mul_le_mul hlower twin (by norm_num : (0 : ℝ) ≤ 0.632) pNonneg) logPositive.le
    rw [← product] at payment
    have bottom : (0.70 : ℝ) ≤ log cutoff * ((2 * (1 / (1.8 * log cutoff))) * 0.632) := by
      field_simp [logPositive.ne']
      nlinarith only [logPositive]
    exact bottom.trans payment
  apply sprintTailBase_volume_from_closedProduct lengthPositive
  change (0.70 : ℝ) ≤ (3 / 32) * log (N : ℝ) * ∏ p ∈ (Icc 3 ⌊cutoff⌋₊).filter Nat.Prime, sieveFactor p
  rw [fromStrict, ← show log cutoff = (3 / 32) * log (N : ℝ) by exact log_exp _]
  exact oddBound

#print axioms sprintTail_mertensProduct_lower
#print axioms sprintTailBase_volumeLowerMertens_GRH

end

end UnifiedSievePilot
