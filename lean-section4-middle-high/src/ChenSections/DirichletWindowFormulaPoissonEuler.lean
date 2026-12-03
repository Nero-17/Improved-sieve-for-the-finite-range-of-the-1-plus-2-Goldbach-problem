import ChenSections.DirichletWindowFormulaPoisson

namespace ChenSections.DirichletWindowFormula
open MeasureTheory Complex Filter Set Zeta23 Zeta23.ThmE
open scoped Topology ArithmeticFunction
noncomputable section

private def poissonEulerTerm {q : ℕ} (χ : DirichletCharacter ℂ q) (a τ : ℝ) (n : ℕ) : ℂ :=
  ((Λ n / Real.sqrt n : ℝ):ℂ) * ((χ n:ℂ) * modulate τ (poisson a) (Real.log n))

private theorem poissonEulerTerm_eq {q : ℕ} (χ : DirichletCharacter ℂ q) (a τ : ℝ) (n : ℕ) :
    poissonEulerTerm χ a τ n = LSeries.term (fun n => (χ n:ℂ)*(Λ n:ℂ)) (((a+1/2:ℝ):ℂ) + I*τ) n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [poissonEulerTerm,LSeries.term_zero]
  have hp : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hnC : (n:ℂ) ≠ 0 := by exact_mod_cast hn
  rw [poissonEulerTerm,modulate,poisson,abs_of_nonneg (Real.log_natCast_nonneg _),
    LSeries.term_of_ne_zero hn,div_eq_mul_inv ((χ n:ℂ)*(Λ n:ℂ)),← Complex.cpow_neg,
    Complex.cpow_def_of_ne_zero hnC]
  have hl : Complex.log (n:ℂ) = (Real.log n : ℂ) := by rw [← Complex.ofReal_natCast,← Complex.ofReal_log hp.le]
  rw [hl]
  have hh : (Real.sqrt n : ℂ)⁻¹ = Complex.exp (-(1/2:ℂ)*(Real.log n : ℂ)) := by
    rw [Real.sqrt_eq_rpow,Real.rpow_def_of_pos hp,Complex.ofReal_exp,← Complex.exp_neg]
    push_cast
    ring_nf
  push_cast
  rw [div_eq_mul_inv,hh]
  simp only [hl]
  calc
    _ = (χ n:ℂ)*(Λ n:ℂ) * (Complex.exp (-(1/2:ℂ)*Real.log n) *
      Complex.exp (-(a:ℂ)*Real.log n) * Complex.exp (-(I*τ*Real.log n))) := by ring
    _ = _ := by
      rw [← Complex.exp_add,← Complex.exp_add]
      congr 2
      ring

theorem poisson_euler {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    {a : ℝ} (ha : 1/2 < a) (τ : ℝ) :
    ∑' n : ℕ, primeTerm (coeff χ) (modulate τ (poisson a)) n =
      ((2*(-logDeriv χ.LFunction (((a+1/2:ℝ):ℂ)+I*τ)).re:ℝ):ℂ) := by
  let s : ℂ := ((a+1/2:ℝ):ℂ)+I*τ
  have hs : 1 < s.re := by simp [s]; linarith
  have h := (DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ hs).hasSum
  have hfirst : HasSum (poissonEulerTerm χ a τ) (-logDeriv χ.LFunction s) := by
    rw [neg_logDeriv_LFunction_eq hχ hs]
    apply h.congr_fun
    intro n
    exact poissonEulerTerm_eq χ a τ n
  have hconj := hfirst.star
  have hsum := hfirst.add hconj
  have he (n : ℕ) : primeTerm (coeff χ) (modulate τ (poisson a)) n =
      poissonEulerTerm χ a τ n + star (poissonEulerTerm χ a τ n) := by
    unfold primeTerm poissonEulerTerm modulate poisson coeff
    rw [RCLike.star_def]
    simp only [abs_neg,map_mul,Complex.conj_ofReal,← Complex.exp_conj, map_neg,Complex.conj_I,Complex.ofReal_neg]
    ring_nf
  rw [show ((2*(-logDeriv χ.LFunction (((a+1/2:ℝ):ℂ)+I*τ)).re:ℝ):ℂ) =
      -logDeriv χ.LFunction s + star (-logDeriv χ.LFunction s) from by
    change _ = _ + (starRingEnd ℂ) _
    rw [Complex.add_conj]]
  exact (hsum.congr_fun he).tsum_eq

end
end ChenSections.DirichletWindowFormula
