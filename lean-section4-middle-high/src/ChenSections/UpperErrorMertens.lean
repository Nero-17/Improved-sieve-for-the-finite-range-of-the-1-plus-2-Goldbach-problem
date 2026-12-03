import ChenSections.UpperErrorMertensLimit
import ChenSections.UpperErrorMertensPowers

namespace ChenSections.UpperErrorMertens

open Finset Real UpperProduct UpperSupportProof UpperErrorMertensLimit UpperErrorMertensPowers
open scoped ArithmeticFunction.vonMangoldt

private theorem hundred : (10:ℝ)^30 ≤ exp 100 := by
  calc
    _ ≤ (2:ℝ)^100 := by norm_num
    _ ≤ (exp 1)^100 := pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) _
    _ = exp 100 := by rw [←exp_nat_mul]; norm_num

private theorem large_cutoff {x : ℝ} (hx : 0 < x) (hlog : 400 ≤ log x) :
    (10 : ℕ)^14 ≤ Nat.sqrt (⌈x⌉₊-1) ∧ x^(-1/4 : ℝ) ≤ 1/10^30 := by
  have hbig : (10:ℝ)^30 ≤ x := hundred.trans ((le_log_iff_exp_le hx).mp (by linarith))
  have hceil := Nat.le_ceil x
  have hnat : (10:ℕ)^28+1 ≤ ⌈x⌉₊ := by exact_mod_cast (show (10:ℝ)^28+1 ≤ ⌈x⌉₊ by linarith)
  constructor
  · rw [Nat.le_sqrt]
    omega
  · rw [rpow_def_of_pos hx,show log x*(-1/4) = -(log x/4) by ring,exp_neg,←one_div]
    exact one_div_le_one_div_of_le (by norm_num) (hundred.trans (exp_le_exp.mpr (by linarith)))

private theorem cutoff_sets {x : ℝ} (hx : 1 < x) :
    integerInterval 1 x = Ioc 0 (⌈x⌉₊-1) ∧
    primesBelow x = (Icc 1 (⌈x⌉₊-1)).filter Nat.Prime := by
  have hc : 0 < ⌈x⌉₊ := Nat.ceil_pos.mpr (by linarith)
  constructor
  · ext n
    simp only [mem_integerInterval,mem_Ioc,←Nat.lt_ceil]
    constructor
    · rintro ⟨ha,hb⟩
      exact ⟨by exact_mod_cast ha,by omega⟩
    · rintro ⟨ha,hb⟩
      exact ⟨by exact_mod_cast ha,by omega⟩
  · ext n
    simp only [mem_primesBelow, mem_filter, mem_Icc, ←Nat.lt_ceil]
    constructor
    · rintro ⟨hp,hb⟩
      exact ⟨⟨hp.one_le,by omega⟩,hp⟩
    · rintro ⟨⟨_,hb⟩,hp⟩
      exact ⟨hp,by omega⟩

theorem strict_product_from_integratedPsi (hpsi : IntegratedPsiBound) {x : ℝ}
    (hx : 0 < x) (hlog : 400 ≤ log x) :
    |exp eulerMascheroniConstant * log x * (∏ p ∈ primesBelow x, mertensFactor p) - 1| ≤ 1/10^11 := by
  have hx23 : 23 ≤ x := by linarith [Real.log_le_sub_one_of_pos hx]
  have hx1 : 1 < x := by linarith
  have hlogpos := log_pos hx1
  obtain ⟨hsqrt,hquarter⟩ := large_cutoff hx hlog
  obtain ⟨hints,hprimes⟩ := cutoff_sets hx1
  let m := ⌈x⌉₊-1
  have hm : 4 ≤ m := by
    have h := Nat.sqrt_le (⌈x⌉₊-1)
    dsimp [m]; nlinarith [hsqrt]
  let logs := ∑ p ∈ primesBelow x, log ((p:ℝ)/(p-1))
  have hpow : |logs - weightedMangoldt 1 x| ≤ 3/(Nat.sqrt m:ℝ) := by
    simpa only [logs,weightedMangoldt,hints,hprimes,m] using prime_power_remainder m hm
  have hM := mangoldt_from_integratedPsi hpsi hx23
  have h1 : 3/(Nat.sqrt m:ℝ) ≤ 3/10^14 := by
    have hs : (10:ℝ)^14 ≤ Nat.sqrt m := by exact_mod_cast hsqrt
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hs
  have h2 : 2*x^(-1/4:ℝ)/log x ≤ 2/10^30 := by
    apply (div_le_iff₀ hlogpos).mpr
    linarith
  have hsmall : |eulerMascheroniConstant + log (log x) - logs| ≤ 1/10^12 := by
    obtain ⟨hpa,hpb⟩ := abs_le.mp (hpow.trans h1)
    obtain ⟨hma,hmb⟩ := abs_le.mp (hM.trans h2)
    rw [abs_le]
    constructor <;> linarith
  have he : exp (-logs) = ∏ p ∈ primesBelow x, mertensFactor p := by
    unfold logs
    rw [←Finset.sum_neg_distrib,Real.exp_sum]
    apply Finset.prod_congr rfl
    intro p hp
    have hpp := (mem_primesBelow.mp hp).1
    have hp1 : (1:ℝ) < p := by exact_mod_cast hpp.one_lt
    rw [exp_neg,exp_log (div_pos (by linarith) (by linarith))]
    unfold mertensFactor
    field_simp
  have heq : exp (eulerMascheroniConstant + log (log x) - logs) =
      exp eulerMascheroniConstant * log x * (∏ p ∈ primesBelow x, mertensFactor p) := by
    rw [sub_eq_add_neg,exp_add,exp_add,exp_log hlogpos,he]
  let e := eulerMascheroniConstant + log (log x) - logs
  have hC := Complex.norm_exp_sub_one_le (x := (e:ℂ)) (by
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact hsmall.trans (by norm_num))
  have hR : |exp e - 1| ≤ 2*|e| := by
    simpa only [← Complex.ofReal_exp,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,
      Real.norm_eq_abs] using hC
  rw [← heq]
  exact hR.trans (by linarith [hsmall])

theorem ordinary_product_from_integratedPsi (hpsi : IntegratedPsiBound) (N : ℕ) (x : ℝ)
    (hN : N ≠ 0) (heven : Even N) (hL : 4600 ≤ log N) (hx : 0 < x) (hxL : 0.089*log N ≤ log x) :
    (1-1/10^10)*Manuscript.singularSeries N/log x ≤ sieveProduct N x ∧
      sieveProduct N x ≤ (1+1/10^10)*Manuscript.singularSeries N/log x :=
  ordinary_product_bounds_of_absolute N x hN heven hL hx hxL
    (strict_product_from_integratedPsi hpsi hx (by linarith))

end ChenSections.UpperErrorMertens
