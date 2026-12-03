import ChenSections.UpperErrorTernary.PrimePowers
import ChenSections.UpperSupportProofProduct

namespace ChenSections.UpperErrorMertensPowers

open Finset Real UpperErrorTernary UpperProduct UpperSupportProof
open scoped ArithmeticFunction.vonMangoldt

private theorem prime_power_sum_le (p K : ℕ) (hp : p.Prime) :
    (∑ k ∈ Icc 1 K, log p * (1/((((p^k : ℕ):ℝ))*log ((p^k : ℕ):ℝ)))) ≤
      log ((p:ℝ)/(p-1)) := by
  have hp1 : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have hp0 := lt_trans zero_lt_one hp1
  have hpos := log_pos hp1
  have hy : |1/(p:ℝ)| < 1 := by
    rw [abs_of_pos (by positivity),div_lt_one hp0]
    exact hp1
  have hseries := Real.hasSum_pow_div_log_of_abs_lt_one hy
  have hs := hseries.summable.sum_le_tsum (range K) (by intros; positivity)
  rw [hseries.tsum_eq] at hs
  have he : log ((p:ℝ)/(p-1)) = -log (1-1/(p:ℝ)) := by
    rw [← Real.log_inv]
    congr 1
    field_simp
  rw [he]
  have hset : Icc 1 K = Ioc 0 K := by ext n; simp only [mem_Icc,mem_Ioc]; omega
  rw [hset]
  have heq (J : ℕ) : (∑ k ∈ Ioc 0 J, log p * (1 / (((p^k:ℕ):ℝ)*log ((p^k:ℕ):ℝ)))) =
      ∑ i ∈ range J, (1/(p:ℝ))^(i+1)/((i:ℝ)+1) := by
    induction J with
    | zero => simp
    | succ J ih =>
      rw [sum_Ioc_succ_top (Nat.zero_le J),sum_range_succ,ih]
      congr 1
      simp only [Nat.cast_pow,Real.log_pow,Nat.cast_add,Nat.cast_one,one_div_pow,
        Nat.cast_succ]
      have hJ : (0:ℝ) < J+1 := by positivity
      field_simp
  rw [heq]
  exact hs

theorem mangoldt_le_log_product (x : ℕ) :
    (∑ d ∈ Ioc 0 x, Λ d/((d:ℝ)*log d)) ≤
      ∑ p ∈ (Icc 1 x).filter Nat.Prime, log ((p:ℝ)/(p-1)) := by
  have hset : Ioc 0 x = Icc 1 x := by ext d; simp only [mem_Icc,mem_Ioc]; omega
  have h := sum_vonMangoldt_mul_eq x (fun d => 1/((d:ℝ)*log d))
  rw [← hset,Nat.primesLE_eq_filter_Icc_one] at h
  simp only [mul_one_div] at h
  rw [h]
  apply sum_le_sum
  intro p hp
  simpa only [mul_one_div] using prime_power_sum_le p (p.log x) (mem_filter.mp hp).2

/-- Both sides of the error from prime powers crossing a finite cutoff. -/
theorem prime_power_remainder (x : ℕ) (hx : 4 ≤ x) :
    |(∑ p ∈ (Icc 1 x).filter Nat.Prime, log ((p:ℝ)/(p-1))) -
      ∑ d ∈ Ioc 0 x, Λ d/((d:ℝ)*log d)| ≤ 3/(Nat.sqrt x:ℝ) := by
  rw [abs_of_nonneg (sub_nonneg.mpr (mangoldt_le_log_product x))]
  linarith only [logF_le x hx]

end ChenSections.UpperErrorMertensPowers
