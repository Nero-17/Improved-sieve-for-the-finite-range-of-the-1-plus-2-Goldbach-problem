import ChenSections.IntegratedZetaPerron
import ChenSections.XiHadamardBridge
import Zeta23.GammaFacts.Series

namespace ChenSections.IntegratedZetaPerron

open Complex

noncomputable def hadamardPair (ρ s : ℂ) : ℂ := 1 / (s - ρ) + 1 / ρ

def zeta_trivial_root (k : ℕ) : ℂ := -2 * ((k : ℂ) + 1)

noncomputable def zeta_linear_coefficient : ℂ :=
  -logDeriv riemannXi 0 - ((Real.eulerMascheroniConstant + Real.log Real.pi : ℝ) : ℂ) / 2 - 1

theorem zeta_linear_coefficient_re : zeta_linear_coefficient.re = -Real.log (2 * Real.pi) := by
  have hxi : (logDeriv riemannXi 0).re =
      (Real.log (4 * Real.pi) - Real.eulerMascheroniConstant) / 2 - 1 :=
    IntegratedZetaBounds.completed_zeta_logDeriv_zero
  unfold zeta_linear_coefficient
  simp only [Complex.sub_re, Complex.neg_re, Complex.div_ofNat_re, Complex.ofReal_re,
    Complex.one_re, hxi]
  rw [Real.log_mul (by norm_num : (4 : ℝ) ≠ 0) Real.pi_ne_zero,
    Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) Real.pi_ne_zero,
    show (4 : ℝ) = 2^2 by norm_num, Real.log_pow]
  norm_num
  ring

theorem neg_logDeriv_zeta_hadamard (t : ℝ) (ht : t ≠ 0) :
    -logDeriv riemannZeta (perronLine t) = zeta_linear_coefficient +
      hadamardPair 1 (perronLine t) -
      (∑' i : RiemannXiZerosIndex, hadamardPair (riemannXiZeros i) (perronLine t)) -
      (∑' k : ℕ, hadamardPair (zeta_trivial_root k) (perronLine t)) := by
  have hright : 0 < (perronLine t).re := by simp
  have h1 : perronLine t ≠ 1 := by
    intro h
    have heq := congrArg Complex.re h
    norm_num at heq
  have h0 : perronLine t ≠ 0 := by
    intro h
    have heq := congrArg Complex.re h
    norm_num at heq
  have hno (i : RiemannXiZerosIndex) : perronLine t ≠ riemannXiZeros i := by
    intro h
    have heq := congrArg Complex.re h
    rw [perronLine_re] at heq
    linarith [riemannXiZeros_re_lt_one i]
  have hlog := logDeriv_riemannZeta_eq hright h1 hno
  have hinteger : perronLine t / 2 ∈ Complex.integerComplement := by
    change perronLine t / 2 ∉ Set.range (fun n : ℤ => (n : ℂ))
    rintro ⟨n, hn⟩
    have hi := congrArg Complex.im hn
    norm_num [Complex.div_ofNat_im, perronLine] at hi
    exact ht (by linarith)
  have hd := Zeta23.DigammaSeries.digamma_series hinteger
  have hterm (k : ℕ) : (1/2 : ℂ) * (1 / ((k : ℂ) + 1) - 1 / (perronLine t / 2 + k + 1)) =
      -(hadamardPair (zeta_trivial_root k) (perronLine t)) := by
    have hk : (k : ℂ) + 1 ≠ 0 := by
      intro h
      have heq := congrArg Complex.re h
      norm_num at heq
      linarith [Nat.cast_nonneg (α := ℝ) k]
    have hshift : perronLine t / 2 + k + 1 ≠ 0 := by
      intro h
      have heq := congrArg Complex.re h
      norm_num [Complex.div_ofNat_re] at heq
      linarith [Nat.cast_nonneg (α := ℝ) k]
    have hscale : perronLine t - zeta_trivial_root k = 2 * (perronLine t / 2 + k + 1) := by
      unfold zeta_trivial_root
      ring
    rw [hadamardPair, hscale, zeta_trivial_root]
    field_simp [hk, hshift]
    ring
  have hsum : (1/2 : ℂ) * (∑' k : ℕ,
      (1 / ((k : ℂ) + 1) - 1 / (perronLine t / 2 + k + 1))) =
      -(∑' k : ℕ, hadamardPair (zeta_trivial_root k) (perronLine t)) := by
    rw [← tsum_mul_left, ← tsum_neg]
    exact tsum_congr hterm
  have htzero : (1/2 : ℂ) * (1 / (perronLine t / 2)) = 1 / perronLine t := by
    field_simp
  change logDeriv riemannZeta (perronLine t) = _ at hlog
  rw [hd] at hlog
  unfold hadamardPair at hsum ⊢
  unfold zeta_linear_coefficient
  push_cast
  linear_combination -hlog + hsum - htzero

end ChenSections.IntegratedZetaPerron
