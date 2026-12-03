import ChenSections.DirichletWindowFormulaEuler

namespace ChenSections.DirichletWindowFormula
open MeasureTheory Complex Filter Set Zeta23 Zeta23.ThmE
open scoped Topology ArithmeticFunction
noncomputable section

def negativeTerm {q : ℕ} (χ : DirichletCharacter ℂ q) (a x : ℝ) (n : ℕ) : ℂ :=
  ((Λ n / Real.sqrt n : ℝ):ℂ) * ((χ n : ℂ) * oneSided a x (-Real.log n))

private theorem negativeTerm_eq {q : ℕ} (χ : DirichletCharacter ℂ q) (a : ℝ)
    {x : ℝ} (hx : 1 ≤ x) (n : ℕ) :
    negativeTerm χ a x n =
      (x:ℂ)* LSeries.term (fun n => (χ n:ℂ)*(Λ n:ℂ)) ((a+1/2:ℝ):ℂ) n -
      LSeries.term (fun n => (χ n:ℂ)*(Λ n:ℂ)) ((a+1/2+1:ℝ):ℂ) n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [negativeTerm,LSeries.term_zero]
  have hp : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hp1 : (1:ℝ) ≤ n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have he : Real.exp (-Real.log n) = (n:ℝ)⁻¹ := by rw [Real.exp_neg,Real.exp_log hp]
  have he' : Real.exp (a*(-Real.log n)) = ((n:ℝ)^a)⁻¹ := by
    rw [Real.rpow_def_of_pos hp,← Real.exp_neg]
    congr 1
    ring
  have hle : (n:ℝ)⁻¹ ≤ x := (inv_le_one_of_one_le₀ hp1).trans hx
  rw [negativeTerm,oneSided,he,he',max_eq_left (sub_nonneg.mpr hle),
    LSeries.term_of_ne_zero hn,LSeries.term_of_ne_zero hn]
  have he1 : ((n:ℂ)^((a+1/2:ℝ):ℂ)) = (((n:ℝ)^a * Real.sqrt n:ℝ):ℂ) := by
    rw [← Complex.ofReal_natCast,← Complex.ofReal_cpow hp.le,Real.rpow_add hp,← Real.sqrt_eq_rpow]
  have he2 : ((n:ℂ)^((a+1/2+1:ℝ):ℂ)) = (((n:ℝ)^a * Real.sqrt n * n : ℝ):ℂ) := by
    rw [← Complex.ofReal_natCast,← Complex.ofReal_cpow hp.le,Real.rpow_add hp,Real.rpow_one,
      Real.rpow_add hp,← Real.sqrt_eq_rpow]
  rw [he1,he2]
  push_cast
  ring

theorem negative_sum {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) {a x : ℝ} (ha : 1/2 < a) (hx : 1 ≤ x) :
    HasSum (negativeTerm χ a x)
      ((x:ℂ)*(-logDeriv χ.LFunction ((a+1/2:ℝ):ℂ)) -
        (-logDeriv χ.LFunction ((a+1/2+1:ℝ):ℂ))) := by
  have hL (s : ℝ) (hs : 1 < s) : HasSum
      (LSeries.term (fun n => (χ n : ℂ)*(Λ n:ℂ)) (s:ℂ)) (-logDeriv χ.LFunction (s:ℂ)) := by
    rw [neg_logDeriv_LFunction_eq hχ (by simpa using hs)]
    apply Summable.hasSum
    exact DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ (by simpa using hs)
  apply ((hL (a+1/2) (by linarith)).mul_left (x:ℂ) |>.sub (hL (a+1/2+1) (by linarith))).congr_fun
  intro n
  exact negativeTerm_eq χ a hx n

end
end ChenSections.DirichletWindowFormula
