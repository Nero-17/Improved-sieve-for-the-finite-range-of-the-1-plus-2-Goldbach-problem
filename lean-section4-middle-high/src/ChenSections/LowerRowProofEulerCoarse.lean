import ChenSections.LowerRowProofEuler
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

namespace ChenSections.LowerRowProof
open MeasureTheory Set
open scoped ArithmeticFunction
noncomputable section

/-- The Euler series at and to the right of 2 is bounded by the integral
of twice the three-halves power tail starting at 1. -/
theorem individual_logDeriv_norm_le_four {f : ℕ} [NeZero f] (χ : DirichletCharacter ℂ f)
    {s : ℂ} (hs : 2 ≤ s.re) : ‖logDeriv χ.LFunction s‖ ≤ 4 := by
  let F (n : ℕ) := χ (n : ZMod f) * (ArithmeticFunction.vonMangoldt n : ℂ) / (n : ℂ)^s
  have hsum : HasSum F (-logDeriv χ.LFunction s) := twisted_mangoldt_hasSum χ (by linarith)
  have htail (k : ℕ) : ‖F (k+2)‖ ≤ 2*((k+2 : ℕ) : ℝ)^(-(3/2) : ℝ) := by
    let x : ℝ := (k+2 : ℕ)
    have hx : 1 ≤ x := by dsimp [x]; exact_mod_cast (by omega : 1 ≤ k+2)
    have hx' : 0 < x := by linarith
    have hlog := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx' (1/2 : ℝ))
    rw [Real.log_rpow hx'] at hlog
    have hΛ : ArithmeticFunction.vonMangoldt (k+2) ≤ 2*x^(1/2 : ℝ) := by
      linarith only [hlog, show ArithmeticFunction.vonMangoldt (k+2) ≤ Real.log x from
        ArithmeticFunction.vonMangoldt_le_log]
    unfold F
    rw [norm_div, norm_mul, Complex.norm_natCast_cpow_of_pos (by omega : 0 < k+2),
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    change _ / x^s.re ≤ 2*x^(-(3/2) : ℝ)
    calc
      _ ≤ (2*x^(1/2 : ℝ)) / x^s.re := div_le_div_of_nonneg_right
        ((mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg (χ.norm_le_one _)).trans hΛ)
        (Real.rpow_nonneg hx'.le _)
      _ ≤ (2*x^(1/2 : ℝ)) / x^(2 : ℝ) := div_le_div_of_nonneg_left (by positivity)
        (Real.rpow_pos_of_pos hx' _) (Real.rpow_le_rpow_of_exponent_le hx hs)
      _ = _ := by rw [mul_div_assoc, ← Real.rpow_sub hx']; norm_num
  have anti : AntitoneOn (fun x : ℝ => x^(-(3/2) : ℝ)) (Ici (1 : ℝ)) :=
    fun x hx y _ hxy => Real.rpow_le_rpow_of_nonpos (by exact lt_of_lt_of_le zero_lt_one hx) hxy (by norm_num)
  have hint := integrableOn_Ioi_rpow_of_lt (a := -(3/2 : ℝ)) (by norm_num) (show (0 : ℝ) < 1 by norm_num)
  have hi := AntitoneOn.tsum_comp_add_le_integral 1 (by simpa using anti)
    (by simpa using hint) (fun t ht => Real.rpow_nonneg (by linarith [show (1 : ℝ) < t by simpa using ht]) _)
  rw [integral_Ioi_rpow_of_lt (by norm_num) (by norm_num)] at hi
  have hts : (∑' k : ℕ, ((k+2 : ℕ) : ℝ)^(-(3/2) : ℝ)) ≤ 2 := by
    norm_num at hi
    simpa only [Nat.cast_add, Nat.cast_ofNat, add_assoc, one_add_one_eq_two] using hi
  have hsF := hsum.summable.norm
  have hs₂ := (summable_nat_add_iff 2).mpr hsF
  have hp := (summable_nat_add_iff 2).mpr (Real.summable_nat_rpow.mpr (by norm_num : (-(3/2) : ℝ) < -1))
  have htot := hs₂.tsum_le_tsum htail (hp.mul_left 2)
  rw [tsum_mul_left] at htot
  have hsplit := hsF.sum_add_tsum_nat_add 2
  have hfirst : (∑ n ∈ Finset.range 2, ‖F n‖) = 0 := by simp [Finset.sum_range_succ, F]
  rw [hfirst, zero_add] at hsplit
  rw [← norm_neg, ← hsum.tsum_eq]
  apply (norm_tsum_le_tsum_norm hsF).trans
  rw [← hsplit]
  linarith only [htot,hts]

end
end ChenSections.LowerRowProof
