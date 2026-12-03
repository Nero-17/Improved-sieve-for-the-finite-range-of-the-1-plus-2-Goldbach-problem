import ChenSections.Section4SpectralPoisson
import ChenSections.LowerRowProofEulerCoarse
import Mathlib.NumberTheory.LSeries.Dirichlet

namespace ChenSections.Section4Spectrum
open Complex ArithmeticFunction
noncomputable section

def realDirichletSeries (f : ℕ → ℝ) (σ : ℝ) : ℝ := ∑' n : ℕ, f n/(n:ℝ)^σ

private theorem cast_real_series (f : ℕ → ℝ) {σ : ℝ} (hσ : 0<σ) :
    LSeries (fun n => (f n:ℂ)) σ = (realDirichletSeries f σ:ℂ) := by
  unfold LSeries realDirichletSeries
  rw [Complex.ofReal_tsum]
  apply tsum_congr
  intro n
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · simp [Real.zero_rpow hσ.ne']
  · rw [LSeries.term_of_ne_zero hn.ne',Complex.ofReal_div,Complex.ofReal_cpow (Nat.cast_nonneg _)]
    norm_cast

/-- The positive numerator and denominator in the verifier arise from the genuine
von Mangoldt convolution with the constant-one Dirichlet series. -/
theorem real_mangoldt_ratio {σ : ℝ} (hσ : 1<σ) :
    0<realDirichletSeries (fun _ => 1) σ ∧
      realDirichletSeries ArithmeticFunction.vonMangoldt σ =
        realDirichletSeries (fun n => Real.log n) σ / realDirichletSeries (fun _ => 1) σ := by
  have hs : 1<(σ:ℂ).re := hσ
  have hp := zero_lt_one.trans hσ
  have hOne : LSeries 1 (σ:ℂ) = (realDirichletSeries (fun _ => 1) σ:ℂ) := by
    rw [← cast_real_series (fun _ => (1:ℝ)) hp]
    congr 1
  have hpos := riemannZeta_re_pos_of_one_lt hσ
  rw [← LSeries_one_eq_riemannZeta hs,hOne] at hpos
  change 0<realDirichletSeries (fun _ => 1) σ at hpos
  have hm := LSeries_convolution' (ArithmeticFunction.LSeriesSummable_vonMangoldt hs)
    (LSeriesSummable_one_iff.mpr hs)
  rw [ArithmeticFunction.convolution_vonMangoldt_const_one,hOne] at hm
  have hlog : LSeries (fun n : ℕ => Complex.log (n:ℂ)) σ =
      (realDirichletSeries (fun n => Real.log n) σ:ℂ) := by
    simpa only [Complex.natCast_log] using cast_real_series (fun n => Real.log n) hp
  change LSeries (fun n : ℕ => Complex.log (n:ℂ)) σ =
    LSeries (fun n => (ArithmeticFunction.vonMangoldt n:ℂ)) σ *
      (realDirichletSeries (fun _ => 1) σ:ℂ) at hm
  rw [hlog,cast_real_series _ hp,←Complex.ofReal_mul] at hm
  exact ⟨hpos,(eq_div_iff hpos.ne').mpr (Complex.ofReal_injective hm).symm⟩

/-- Uniform Euler term estimate down to the open abscissa one, with the exact
positive Dirichlet ratio used by the narrow Poisson zero-count modes. -/
theorem logDeriv_positive_ratio {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1 < s.re) : ‖logDeriv χ.LFunction s‖ ≤
      realDirichletSeries (fun n => Real.log n) s.re / realDirichletSeries (fun _ => 1) s.re := by
  let F (n : ℕ) := χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ)/(n:ℂ)^s
  have hf : HasSum F (-logDeriv χ.LFunction s) := LowerRowProof.twisted_mangoldt_hasSum χ hs
  have hp := zero_lt_one.trans hs
  let G (n : ℕ) := ArithmeticFunction.vonMangoldt n/(n:ℝ)^s.re
  have ht := (ArithmeticFunction.LSeriesSummable_vonMangoldt (s:=(s.re:ℂ)) hs).norm
  have hg : Summable G := by
    refine ht.congr ?_
    intro n
    rw [LSeries.norm_term_eq]
    rcases Nat.eq_zero_or_pos n with rfl|hn
    · simp [G]
    · simp [G,hn.ne',abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  have hterm (n : ℕ) : ‖F n‖ ≤ G n := by
    rcases Nat.eq_zero_or_pos n with rfl|hn
    · simp [F,G]
    · unfold F G
      rw [norm_div,norm_mul,Complex.norm_natCast_cpow_of_pos hn,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      exact div_le_div_of_nonneg_right
        (mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg (χ.norm_le_one _)) (by positivity)
  rw [← (real_mangoldt_ratio hs).2,←norm_neg,←hf.tsum_eq]
  exact (norm_tsum_le_tsum_norm hf.summable.norm).trans (hf.summable.norm.tsum_le_tsum hterm hg)

end
end ChenSections.Section4Spectrum
