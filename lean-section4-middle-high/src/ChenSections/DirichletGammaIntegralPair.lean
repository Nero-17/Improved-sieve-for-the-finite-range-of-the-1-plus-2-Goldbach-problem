import ChenSections.DirichletGammaIntegralSeries
import ChenSections.DirichletLaplaceKernel
import Zeta23.ExplicitFormula

namespace ChenSections.DirichletGammaIntegral
noncomputable section
open Complex MeasureTheory Zeta23 Set DirichletLaplaceKernel
open scoped FourierTransform

def laplacePair (k : ℝ → ℂ) (b : ℝ) : ℂ := ∫ u, k u * evenWeight (2*b) u

theorem even_weight_integrable {a : ℝ} (ha : 0<a) : Integrable (evenWeight a) := by
  have h := EF.integrable_exp_neg_abs_half.comp_mul_left' (show (2*a) ≠ 0 by positivity)
  apply h.congr
  filter_upwards with u
  unfold evenWeight
  rw [abs_mul,abs_of_pos (show 0<2*a by positivity)]
  congr 2
  ring

theorem continuousTransform {k : ℝ → ℂ} (hi : Integrable k) :
    Continuous (fun t : ℝ => paperFT k t) := by
  simp_rw [EF.paperFT_ofReal_eq_fourier]
  exact (EF.continuous_fourier_of_integrable hi).comp (by fun_prop)

theorem fourierIntegrable {k : ℝ → ℂ} (hi : Integrable k) {C : ℝ}
    (hc : ∀ t : ℝ, ‖paperFT k t‖ ≤ C/(1+t^2)) : Integrable (𝓕 k) := by
  have hf := integrable_transform_of_decay (continuousTransform hi) hc
  apply (hf.comp_mul_left' (show -(2*Real.pi) ≠ 0 from neg_ne_zero.mpr (mul_ne_zero (by norm_num) Real.pi_ne_zero))).congr
  filter_upwards with t
  rw [Zeta23.fourier_eq_paperFT]
  congr 1
  push_cast
  ring

theorem pairedKernel {k : ℝ → ℂ} (hk : Continuous k) (hi : Integrable k) {C : ℝ}
    (hc : ∀ t : ℝ, ‖paperFT k t‖ ≤ C/(1+t^2)) {b : ℝ} (hb : 0 < b) :
    (1/(2*Real.pi):ℂ) * (∫ t : ℝ, paperFT k t * (rationalKernel b t:ℂ)) = laplacePair k b := by
  unfold laplacePair
  rw [EF.integral_k_mul_weight hk hi (fourierIntegrable hi hc) (even_weight_integrable (by positivity))]
  congr 1
  apply integral_congr_ae
  filter_upwards with t
  congr 1
  have h : (∫ u : ℝ, evenWeight (2*b) u * cexp (-I*(t:ℂ)*u)) =
      paperFT (evenWeight (2*b)) ((-t:ℝ):ℂ) := by
    unfold paperFT
    congr 1
    funext u
    push_cast
    rw [mul_neg,neg_mul,neg_mul]
  rw [h,evenWeight_transform_real (by positivity)]
  norm_cast
  unfold rationalKernel
  field_simp


theorem transformAtZero {k : ℝ → ℂ} (hk : Continuous k) (hi : Integrable k) {C : ℝ}
    (hc : ∀ t : ℝ, ‖paperFT k t‖ ≤ C/(1+t^2)) :
    (1/(2*Real.pi):ℂ) * (∫ t : ℝ, paperFT k t) = k 0 := by
  simpa using (EF.paper_inversion hk hi (fourierIntegrable hi hc) 0).symm

theorem integrable_kernel_mul {F : ℝ → ℂ} (hf : Integrable F) {b : ℝ} (hb : 0<b) :
    Integrable (fun t => F t * (rationalKernel b t:ℂ)) := by
  apply hf.mul_bdd (c:=1/b) (Complex.continuous_ofReal.comp (continuous_kernel hb)).aestronglyMeasurable
  refine ae_of_all _ (fun t => ?_)
  simpa only [Function.comp_apply, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (kernel_nonnegative hb t)] using kernel_le hb t

end
end ChenSections.DirichletGammaIntegral
