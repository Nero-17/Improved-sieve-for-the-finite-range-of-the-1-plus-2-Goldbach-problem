import ChenSections.DirichletGammaIntegral

namespace ChenSections.DirichletGammaIntegral
noncomputable section
open Complex MeasureTheory Zeta23

theorem integrable_digamma_mul {k : ℝ → ℂ} (hi : Integrable k) {C : ℝ}
    (hc : ∀ t : ℝ, ‖paperFT k t‖ ≤ C/(1+t^2)) {b : ℝ} (hb : 0<b) (hb' : b<1) :
    Integrable (fun t : ℝ => paperFT k t * (verticalDigamma b t:ℂ)) := by
  let F := fun t : ℝ => paperFT k t
  have hF : Continuous F := continuousTransform hi
  have hI : Integrable F := integrable_transform_of_decay hF hc
  have hT : Integrable (fun t => F t * (totalCorrection b t:ℂ)) := by
    apply (integrable_correction_majorant hF hc hb hb').mono'
      (hF.mul (Complex.continuous_ofReal.comp (continuous_totalCorrection hb))).aestronglyMeasurable
    filter_upwards with t
    have hnn := (correction_hasSum hb hb' t).nonneg (fun n => correction_nonneg hb n t)
    simp [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hnn]
  apply ((hT.sub (hI.mul_const (Real.eulerMascheroniConstant:ℂ))).sub (integrable_kernel_mul hI hb)).congr
  apply ae_of_all
  intro t
  change (F t*(totalCorrection b t:ℂ)-F t*(Real.eulerMascheroniConstant:ℂ))-F t*(rationalKernel b t:ℂ) = _
  unfold totalCorrection
  push_cast
  change _ = F t*(verticalDigamma b t:ℂ)
  ring

theorem gamma_conductor_integral_eq {k : ℝ → ℂ} (hk : Continuous k) (hi : Integrable k) {C : ℝ}
    (hc : ∀ t : ℝ, ‖paperFT k t‖ ≤ C/(1+t^2)) {b : ℝ} (hb : 0<b) (hb' : b<1) (q : ℝ) :
    (1/(2*Real.pi):ℂ)*(∫ t : ℝ, paperFT k t*((verticalDigamma b t+Real.log (q/Real.pi):ℝ):ℂ)) =
      gammaIntegral k b + k 0*(Real.log (q/Real.pi):ℂ) := by
  have hF := integrable_transform_of_decay (continuousTransform hi) hc
  simp_rw [Complex.ofReal_add,mul_add]
  rw [integral_add (integrable_digamma_mul hi hc hb hb') (hF.mul_const _),integral_mul_const,
    ← transformAtZero hk hi hc]
  unfold gammaIntegral
  ring

end
end ChenSections.DirichletGammaIntegral
