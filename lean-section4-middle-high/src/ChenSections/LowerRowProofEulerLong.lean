import ChenSections.LowerRowProofEuler
import ChenSections.LowerRowProofTrans
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

namespace ChenSections.LowerRowProof
open MeasureTheory Set Finset
open scoped ArithmeticFunction
noncomputable section

/-- A nine-decimal upper bound for the inverse fourth root of n to the seventh power.
The integer square roots propose the rational and the fourth-power test certifies it. -/
private def fourthRootBound (n : ℕ) : ℚ :=
  ((Nat.sqrt (Nat.sqrt (10^36 / n^7)) + 1 : ℕ) : ℚ) / 10^9

private def longTermBound (n : ℕ) : ℚ :=
  if IsPrimePow n then (Bound.logarithm n.minFac).hi * fourthRootBound n else 0

private def checkLongTerm (n : ℕ) : Bool :=
  if IsPrimePow n then (Bound.logarithm n.minFac).valid &&
    decide ((0 : ℚ) ≤ fourthRootBound n ∧ 1 ≤ (n : ℚ)^7*(fourthRootBound n)^4)
  else true

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem long_finite_check :
    (List.range 1025).all checkLongTerm = true ∧
      (∑ n ∈ range 1025, longTermBound n) ≤ 0.866 := by
  decide +kernel

private theorem long_finite_bound {n : ℕ} (hn : n < 1025) {σ : ℝ} (hσ : 7/4 ≤ σ) :
    ArithmeticFunction.vonMangoldt n / (n : ℝ)^σ ≤ (longTermBound n : ℝ) := by
  by_cases hprime : IsPrimePow n
  · have hk := List.all_eq_true.mp long_finite_check.1 n (List.mem_range.mpr hn)
    simp only [checkLongTerm, ite_eq_left hprime, Bool.and_eq_true_iff, decide_eq_true_eq] at hk
    have hx : 1 ≤ (n : ℝ) := Nat.one_le_cast.mpr (by have := hprime.two_le; omega)
    have hp := lt_of_lt_of_le zero_lt_one hx
    have hw : 0 ≤ ((fourthRootBound n : ℚ) : ℝ) := by exact_mod_cast hk.2.1
    have ht : (1 : ℝ) ≤ (n : ℝ)^7 * ((fourthRootBound n : ℚ) : ℝ)^4 := by exact_mod_cast hk.2.2
    have hpow : 1/(n : ℝ)^(7/4 : ℝ) ≤ (fourthRootBound n : ℝ) := by
      apply (pow_le_pow_iff_left₀ (by positivity) hw (by decide : (4 : ℕ) ≠ 0)).mp
      have he : ((n : ℝ)^(7/4 : ℝ))^4 = (n : ℝ)^7 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hp.le]
        norm_num
      rw [div_pow, one_pow, he]
      exact (div_le_iff₀ (pow_pos hp 7)).2 (by simpa only [mul_comm] using ht)
    have hσ' := (one_div_le_one_div_of_le (Real.rpow_pos_of_pos hp (7/4))
      (Real.rpow_le_rpow_of_exponent_le hx hσ)).trans hpow
    have hl := ((Bound.logarithm n.minFac).sound hk.1).2
    simp only [Rat.cast_natCast] at hl
    rw [ArithmeticFunction.vonMangoldt_apply, ite_eq_left hprime, longTermBound, ite_eq_left hprime,
      Rat.cast_mul, div_eq_mul_one_div]
    exact mul_le_mul hl hσ' (by positivity)
      ((Real.log_nonneg (Nat.one_le_cast.mpr (Nat.minFac_pos n))).trans hl)
  · simp [ArithmeticFunction.vonMangoldt_apply, longTermBound, hprime]

private theorem long_tail_bound {n : ℕ} (hn : 0 < n) {σ : ℝ} (hσ : 7/4 ≤ σ) :
    ArithmeticFunction.vonMangoldt n / (n : ℝ)^σ ≤ (3/2)*(n : ℝ)^(-(3/2) : ℝ) := by
  have hx : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hx₁ : 1 ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hpow := Real.rpow_pos_of_pos hx (1/4 : ℝ)
  have hlog := Real.log_le_sub_one_of_pos (div_pos hpow (Real.exp_pos 1))
  rw [Real.log_div hpow.ne' (Real.exp_pos 1).ne', Real.log_rpow hx, Real.log_exp] at hlog
  have he := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 4
  norm_num [sum_range_succ, Nat.factorial] at he
  have hcoef : 1/Real.exp 1 ≤ (3/8 : ℝ) := (div_le_iff₀ (Real.exp_pos 1)).mpr (by linarith)
  have hscaled := mul_le_mul_of_nonneg_left hcoef hpow.le
  rw [← div_eq_mul_one_div] at hscaled
  have hΛ : ArithmeticFunction.vonMangoldt n ≤ (3/2)*(n : ℝ)^(1/4 : ℝ) := by
    linarith only [hlog, hscaled, ArithmeticFunction.vonMangoldt_le_log (n := n)]
  calc
    _ ≤ ((3/2)*(n : ℝ)^(1/4 : ℝ))/(n : ℝ)^σ :=
      div_le_div_of_nonneg_right hΛ (Real.rpow_nonneg hx.le _)
    _ ≤ ((3/2)*(n : ℝ)^(1/4 : ℝ))/(n : ℝ)^(7/4 : ℝ) := div_le_div_of_nonneg_left
      (by positivity) (Real.rpow_pos_of_pos hx _) (Real.rpow_le_rpow_of_exponent_le hx₁ hσ)
    _ = _ := by rw [mul_div_assoc, ← Real.rpow_sub hx]; norm_num

private theorem three_halves_tail :
    (∑' k : ℕ, ((k+1025 : ℕ) : ℝ)^(-(3/2) : ℝ)) ≤ 1/16 := by
  have hanti : AntitoneOn (fun x : ℝ => x^(-(3/2) : ℝ)) (Ici (1024 : ℝ)) :=
    fun _ hx _ _ hxy => Real.rpow_le_rpow_of_nonpos (by exact (by norm_num : (0 : ℝ) < 1024).trans_le hx) hxy (by norm_num)
  have hi := AntitoneOn.tsum_comp_add_le_integral 1024 (by simpa using hanti)
    (integrableOn_Ioi_rpow_of_lt (by norm_num) (by norm_num))
    (fun t ht => Real.rpow_nonneg (by linarith [show (1024 : ℝ) < t by simpa using ht]) _)
  rw [integral_Ioi_rpow_of_lt (by norm_num) (by norm_num)] at hi
  have hroot : (1024 : ℝ)^(-(3/2 : ℝ)+1) = 1/32 := by
    rw [show -(3/2 : ℝ)+1 = -(1/2 : ℝ) by norm_num, Real.rpow_neg (by norm_num),
      ← Real.sqrt_eq_rpow]
    norm_num
  norm_num only [Nat.cast_ofNat, hroot] at hi
  simpa only [Nat.add_assoc, Nat.reduceAdd] using hi

/-- Uniformly in the height and in the conductor, the Euler logarithmic derivative is
at most 0.960 in norm for real part at least seven quarters. -/
theorem individual_logDeriv_norm_seven_quarters {f : ℕ} [NeZero f]
    (χ : DirichletCharacter ℂ f) {s : ℂ} (hs : 7/4 ≤ s.re) : ‖logDeriv χ.LFunction s‖ ≤ 0.960 := by
  let F (n : ℕ) := χ (n : ZMod f) * (ArithmeticFunction.vonMangoldt n : ℂ)/(n : ℂ)^s
  have hsum : HasSum F (-logDeriv χ.LFunction s) := twisted_mangoldt_hasSum χ (by linarith)
  have hterm (n : ℕ) : ‖F n‖ ≤ ArithmeticFunction.vonMangoldt n / (n : ℝ)^s.re := by
    rcases Nat.eq_zero_or_pos n with rfl|hn
    · simp [F]
    unfold F
    rw [norm_div, norm_mul, Complex.norm_natCast_cpow_of_pos hn, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    exact div_le_div_of_nonneg_right
      (mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg (χ.norm_le_one _)) (by positivity)
  have hfin : (∑ n ∈ range 1025, ‖F n‖) ≤ 0.866 := by
    apply (sum_le_sum fun n h => (hterm n).trans (long_finite_bound (mem_range.mp h) hs)).trans
    have h : ((∑ n ∈ range 1025, longTermBound n : ℚ) : ℝ) ≤ ((0.866 : ℚ) : ℝ) :=
      Rat.cast_le.mpr long_finite_check.2
    push_cast at h
    norm_num at h ⊢
    exact h
  have hsF := hsum.summable.norm
  have hs₂ := (summable_nat_add_iff 1025).mpr hsF
  have hp := (summable_nat_add_iff 1025).mpr (Real.summable_nat_rpow.mpr (by norm_num : (-(3/2) : ℝ) < -1))
  have ht := hs₂.tsum_le_tsum (fun k => (hterm (k+1025)).trans (long_tail_bound (by omega) hs)) (hp.mul_left (3/2))
  rw [tsum_mul_left] at ht
  rw [← norm_neg, ← hsum.tsum_eq]
  apply (norm_tsum_le_tsum_norm hsF).trans
  linarith only [ht, three_halves_tail, hfin, hsF.sum_add_tsum_nat_add 1025]

theorem individual_logDeriv_real_long {f : ℕ} [NeZero f] (χ : DirichletCharacter ℂ f)
    (t : ℝ) : (logDeriv χ.LFunction (7/4 + Complex.I*t)).re ≤ 0.964 := by
  exact (Complex.re_le_norm _).trans ((individual_logDeriv_norm_seven_quarters χ
    (by norm_num [Complex.add_re, Complex.mul_re] : (7/4 : ℝ) ≤ (7/4 + Complex.I*t).re)).trans (by norm_num))

end
end ChenSections.LowerRowProof
