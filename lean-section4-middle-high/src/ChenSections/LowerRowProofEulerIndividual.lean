import ChenSections.LowerRowProofEuler
import ChenSections.LowerRowProofTrans

namespace ChenSections.LowerRowProof

open DirichletCharacter Finset
open scoped ArithmeticFunction
noncomputable section

/-- Nine-decimal upper witnesses for the inverse powers at the prime powers through 128.
Every used entry is checked by raising it to the hundredth power. -/
private def powerNumerator : ℕ → ℕ
  | 2 => 185565447
  | 3 => 69278002
  | 4 => 34434535
  | 5 => 20021790
  | 7 => 8839176
  | 8 => 6389860
  | 9 => 4799442
  | 11 => 2947242
  | 13 => 1963893
  | 16 => 1185738
  | 17 => 1023315
  | 19 => 780960
  | 23 => 490910
  | 25 => 400873
  | 27 => 332496
  | 29 => 279495
  | 31 => 237680
  | 32 => 220032
  | 37 => 154622
  | 41 => 120486
  | 43 => 107318
  | 47 => 86458
  | 49 => 78132
  | 53 => 64567
  | 59 => 49755
  | 61 => 45883
  | 64 => 40831
  | 67 => 36530
  | 71 => 31728
  | 73 => 29657
  | 79 => 24478
  | 81 => 23035
  | 83 => 21710
  | 89 => 18323
  | 97 => 14865
  | 101 => 13475
  | 103 => 12848
  | 107 => 11712
  | 109 => 11196
  | 113 => 10257
  | 121 => 8687
  | 125 => 8027
  | 127 => 7723
  | 128 => 7577
  | _ => 0

private def powerWitness (n : ℕ) : ℚ := powerNumerator n / 10^9
private def termWitness (n : ℕ) : ℚ :=
  if IsPrimePow n then (Bound.logarithm n.minFac).hi * powerWitness n else 0

private def checkPower (n : ℕ) : Bool :=
  if IsPrimePow n then (Bound.logarithm n.minFac).valid &&
    decide ((0 : ℚ) ≤ powerWitness n ∧ 1 ≤ (n : ℚ)^243 * (powerWitness n)^100)
  else true

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem finite_checks :
    (List.range 129).all checkPower = true ∧ (∑ n ∈ range 129, termWitness n) ≤ 0.315 ∧
    (1.637 : ℚ) ≤ ∑ n ∈ range 129, 1/(n : ℚ)^2 := by decide +kernel

private theorem finite_mangoldt_bound {n : ℕ} (hn : n < 129) :
    ArithmeticFunction.vonMangoldt n / (n : ℝ)^(2.43 : ℝ) ≤ (termWitness n : ℝ) := by
  by_cases hprime : IsPrimePow n
  · have hk := List.all_eq_true.mp finite_checks.1 n (List.mem_range.mpr hn)
    simp only [checkPower, ite_eq_left hprime, Bool.and_eq_true_iff, decide_eq_true_eq] at hk
    have hp : 0 < (n : ℝ) := Nat.cast_pos.mpr (by have := hprime.two_le; omega)
    have hw : 0 ≤ ((powerWitness n : ℚ) : ℝ) := by exact_mod_cast hk.2.1
    have hcheck : (1 : ℝ) ≤ (n : ℝ)^243 * ((powerWitness n : ℚ) : ℝ)^100 := by exact_mod_cast hk.2.2
    have hpow : 1/(n : ℝ)^(2.43 : ℝ) ≤ (powerWitness n : ℝ) := by
      apply (pow_le_pow_iff_left₀ (by positivity) hw (by decide : (100 : ℕ) ≠ 0)).mp
      have he : ((n : ℝ)^(2.43 : ℝ))^100 = (n : ℝ)^243 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hp.le]
        norm_num
      rw [div_pow, one_pow, he]
      exact (div_le_iff₀ (pow_pos hp 243)).2 (by simpa only [mul_comm] using hcheck)
    have hl := ((Bound.logarithm n.minFac).sound hk.1).2
    simp only [Rat.cast_natCast] at hl
    rw [ArithmeticFunction.vonMangoldt_apply, ite_eq_left hprime, termWitness, ite_eq_left hprime,
      Rat.cast_mul, div_eq_mul_one_div]
    exact mul_le_mul hl hpow (by positivity)
      ((Real.log_nonneg (Nat.one_le_cast.mpr (Nat.minFac_pos n))).trans hl)
  · simp [ArithmeticFunction.vonMangoldt_apply, termWitness, hprime]

private theorem mangoldt_tail {n : ℕ} (hn : 0 < n) :
    ArithmeticFunction.vonMangoldt n/(n : ℝ)^(2.43 : ℝ) ≤ 1/(n : ℝ)^2 := by
  have h : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hpow := Real.rpow_pos_of_pos h (0.43 : ℝ)
  have hlog := Real.log_le_sub_one_of_pos (div_pos hpow (Real.exp_pos 1))
  rw [Real.log_div hpow.ne' (Real.exp_pos 1).ne', Real.log_rpow h, Real.log_exp] at hlog
  have hexp : 1 ≤ (0.43 : ℝ)*Real.exp 1 := by
    have := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 3
    norm_num [sum_range_succ, Nat.factorial] at this
    linarith
  have hcoef : 1/Real.exp 1 ≤ (0.43 : ℝ) := (div_le_iff₀ (Real.exp_pos 1)).mpr hexp
  have hΛ : ArithmeticFunction.vonMangoldt n ≤ (n : ℝ)^(0.43 : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hcoef hpow.le
    rw [← div_eq_mul_one_div] at hmul
    linarith [ArithmeticFunction.vonMangoldt_le_log (n := n)]
  rw [show (2.43 : ℝ) = 2 + 0.43 by norm_num, Real.rpow_add h, Real.rpow_two]
  apply (div_le_div_iff₀ (mul_pos (sq_pos_of_pos h) hpow) (sq_pos_of_pos h)).2
  simpa only [one_mul, mul_comm] using mul_le_mul_of_nonneg_right hΛ (sq_nonneg (n : ℝ))

private theorem inverse_square_tail :
    (∑' k : ℕ, 1/((k+129 : ℕ) : ℝ)^2) ≤ 0.008 := by
  have hs := hasSum_zeta_two.summable.sum_add_tsum_nat_add 129
  rw [hasSum_zeta_two.tsum_eq] at hs
  have hfin : (1.637 : ℝ) ≤ ∑ n ∈ range 129, 1/(n : ℝ)^2 := by
    have h : ((1.637 : ℚ) : ℝ) ≤ ((∑ n ∈ range 129, 1/(n : ℚ)^2 : ℚ) : ℝ) :=
      Rat.cast_le.mpr finite_checks.2.2
    push_cast at h
    norm_num at h ⊢
  have hp : Real.pi^2/6 ≤ 1.645 := by nlinarith [Real.pi_lt_d4, Real.pi_pos]
  linarith

/-- Uniform individual Euler bound needed by the ordinary lower sieve. -/
theorem individual_logDeriv_norm_le {f : ℕ} [NeZero f] (χ : DirichletCharacter ℂ f) :
    ‖logDeriv χ.LFunction (2.43 : ℂ)‖ ≤ 0.324 := by
  let F (n : ℕ) := χ (n : ZMod f) * (ArithmeticFunction.vonMangoldt n : ℂ) / (n : ℂ)^(2.43 : ℂ)
  have hsum : HasSum F (-logDeriv χ.LFunction 2.43) :=
    twisted_mangoldt_hasSum χ (by norm_num)
  have hnorm (n : ℕ) : ‖F n‖ ≤ ArithmeticFunction.vonMangoldt n / (n : ℝ)^(2.43 : ℝ) := by
    rcases Nat.eq_zero_or_pos n with rfl|hn
    · norm_num [F]
    unfold F
    rw [norm_div, norm_mul, Complex.norm_natCast_cpow_of_pos hn, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    have hexp : (2.43 : ℂ).re = (2.43 : ℝ) := by norm_num
    rw [hexp]
    exact div_le_div_of_nonneg_right
      (mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg (χ.norm_le_one _)) (by positivity)
  have hfin : (∑ n ∈ range 129, ‖F n‖) ≤ 0.315 := by
    apply (sum_le_sum (fun n h => (hnorm n).trans (finite_mangoldt_bound (mem_range.mp h)))).trans
    have h : ((∑ n ∈ range 129, termWitness n : ℚ) : ℝ) ≤ ((0.315 : ℚ) : ℝ) :=
      Rat.cast_le.mpr finite_checks.2.1
    push_cast at h
    norm_num at h ⊢
    exact h
  have hs := hsum.summable.norm
  have htail := (summable_nat_add_iff 129).mpr hs
  have ht := (summable_nat_add_iff 129).mpr hasSum_zeta_two.summable
  have htail' := (htail.tsum_le_tsum (fun n => (hnorm (n+129)).trans (mangoldt_tail (by omega))) ht).trans
    inverse_square_tail
  rw [← norm_neg, ← hsum.tsum_eq]
  exact (norm_tsum_le_tsum_norm hs).trans (by linarith [hs.sum_add_tsum_nat_add 129])

theorem individual_logDeriv_real_le {f : ℕ} [NeZero f] (χ : DirichletCharacter ℂ f) :
    (logDeriv χ.LFunction (2.43 : ℂ)).re ≤ 0.324 :=
  (Complex.re_le_norm _).trans (individual_logDeriv_norm_le χ)

end
end ChenSections.LowerRowProof
