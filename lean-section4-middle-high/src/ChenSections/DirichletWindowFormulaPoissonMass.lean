import ChenSections.DirichletWindowFormulaPoissonEuler
import ChenSections.DirichletWindowFormulaLaplace

namespace ChenSections.DirichletWindowFormula
open MeasureTheory Complex Filter Set Zeta23 Zeta23.ThmE DirichletLaplaceKernel
open scoped Topology ArithmeticFunction
noncomputable section

/-- The genuine Poisson sum over all nontrivial zeros with their analytic multiplicities. -/
theorem poisson_mass [GeneralizedRiemannHypothesis] {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hq : 1 < q) (hprim : χ.IsPrimitive) {a : ℝ} (ha : 1/2 < a) (τ : ℝ) :
    let Z := LZeros (LSeam_of hq hprim)
    ∑' ρ : Z.carrier, (Z.mult ρ : ℝ) * (a/(a^2+(ρ.val.im-τ)^2)) =
      (logDeriv χ.LFunction (((a+1/2:ℝ):ℂ)+I*τ)).re +
        (spectralArch (parity χ) q (modulate τ (poisson a))).re/2 := by
  let Z := LZeros (LSeam_of hq hprim)
  let weight := fun ρ : Z.carrier => (Z.mult ρ : ℝ) * (a/(a^2+(ρ.val.im-τ)^2))
  obtain ⟨_,h⟩ := poisson_formula χ hq hprim ha τ
  have he (ρ : Z.carrier) : (Z.mult ρ : ℂ) * paperFT (modulate τ (poisson a)) (gammaOf ρ) =
      (2:ℂ) * (weight ρ : ℂ) := by
    rw [actual_gamma hprim ρ.prop,transform_modulate]
    change (Z.mult ρ : ℂ) * paperFT (evenWeight a) _ = _
    rw [evenWeight_transform_real (by linarith : 0 < a)]
    unfold weight
    push_cast
    ring
  change _ = -(∑' n : ℕ, primeTerm (coeff χ) (modulate τ (poisson a)) n) +
    spectralArch (parity χ) q _ at h
  rw [tsum_congr he,tsum_mul_left,← Complex.ofReal_tsum,poisson_euler χ (ne_one_of_primitive hq hprim) ha τ] at h
  have hr := congrArg Complex.re h
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.add_re,Complex.neg_re,
    (show (2:ℂ).re = 2 from rfl),mul_zero,sub_zero] at hr
  change (∑' ρ, weight ρ) = _
  linarith

end
end ChenSections.DirichletWindowFormula
