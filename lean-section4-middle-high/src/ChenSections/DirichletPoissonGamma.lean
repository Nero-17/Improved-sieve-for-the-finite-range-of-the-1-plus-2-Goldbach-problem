import ChenSections.DirichletGammaIntegral
import ChenSections.DirichletWindowFormulaPoisson
import ChenSections.DirichletWindowFormulaLaplace

namespace ChenSections.DirichletPoissonGamma

open MeasureTheory Complex Zeta23 DirichletGammaIntegral DirichletLaplaceKernel
open DirichletWindowFormula

noncomputable section

private theorem rational_series {b : ℝ} (τ : ℝ)
    (h : ((b : ℂ) + I * (τ / 2 : ℝ)) ∈ Complex.integerComplement) :
    HasSum (fun n : ℕ => 1 / ((n : ℝ) + 1) - rationalKernel (b + n + 1) τ)
      (verticalDigamma b τ + Real.eulerMascheroniConstant + rationalKernel b τ) := by
  have hs := (Zeta23.DigammaSeries.hasSum_digamma_series h).map
    Complex.reCLM Complex.continuous_re
  have hinv (x : ℝ) :
      (1 / ((x : ℂ) + I * (τ / 2 : ℝ))).re = rationalKernel x τ := by
    simp [one_div, Complex.inv_re, Complex.normSq_apply, rationalKernel, pow_two]
  convert hs using 1
  · ext n
    have heq : ((b : ℂ) + I * (τ / 2 : ℝ)) + (n : ℂ) + 1 =
        ((b + n + 1 : ℝ) : ℂ) + I * (τ / 2 : ℝ) := by push_cast; ring
    change _ = (1 / ((n : ℂ) + 1) -
      1 / (((b : ℂ) + I * (τ / 2 : ℝ)) + n + 1)).re
    have hfirst : ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) = 1 / ((n : ℂ) + 1) := by push_cast; rfl
    rw [Complex.sub_re, heq, hinv, ← hfirst, Complex.ofReal_re]
  · change _ = (Complex.digamma ((b : ℂ) + I * (τ / 2 : ℝ)) +
      (Real.eulerMascheroniConstant : ℂ) + 1 / ((b : ℂ) + I * (τ / 2 : ℝ))).re
    rw [Complex.add_re, Complex.add_re, Complex.ofReal_re, hinv]
    rfl

private theorem poisson_pair {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (τ : ℝ) :
    laplacePair (modulate τ (poisson a)) b = (rationalKernel (b+a/2) τ : ℂ) := by
  have hfun : (fun u : ℝ => modulate τ (poisson a) u * evenWeight (2*b) u) =
      fun u : ℝ => evenWeight (a+2*b) u * Complex.exp (I * ((-τ : ℝ) : ℂ) * u) := by
    funext u
    unfold modulate poisson evenWeight
    rw [show -(I * (τ : ℂ) * u) = I * ((-τ : ℝ) : ℂ) * u by push_cast; ring]
    rw [mul_right_comm, ← Complex.ofReal_mul, ← Real.exp_add]
    congr 3
    ring
  unfold laplacePair
  rw [hfun]
  change paperFT (evenWeight (a+2*b)) ((-τ : ℝ) : ℂ) = _
  rw [evenWeight_transform_real (by positivity)]
  congr 1
  unfold rationalKernel
  rw [show a+2*b = 2*(b+a/2) by ring]
  have hden : 0 < (b+a/2)^2+(τ/2)^2 := by positivity
  field_simp

theorem poisson_gamma {a b : ℝ} (ha : 1/2 ≤ a) (hb : 0 < b) (hb' : b < 1) (τ : ℝ)
    (hshift : (((b+a/2 : ℝ) : ℂ) + I * (τ/2 : ℝ)) ∈ Complex.integerComplement) :
    gammaIntegral (modulate τ (poisson a)) b = (verticalDigamma (b+a/2) τ : ℂ) := by
  have ha0 : 0 < a := by linarith
  have hc : Continuous (modulate τ (poisson a)) := by unfold modulate poisson; fun_prop
  have hm : Integrable (modulate τ (poisson a)) := by
    apply (poisson_integrable ha).mono hc.aestronglyMeasurable
    filter_upwards with u
    rw [norm_modulate]
  have h0 : modulate τ (poisson a) 0 = 1 := by simp [modulate, poisson]
  have hs := (rational_series τ hshift).map Complex.ofRealCLM Complex.continuous_ofReal
  rw [gammaIntegral_eq hc hm (poisson_decay ha τ) hb hb', h0, mul_one,
    poisson_pair ha0 hb τ]
  have heq (n : ℕ) : 1 / ((n : ℂ) + 1) - laplacePair (modulate τ (poisson a)) ((n:ℝ)+1+b) =
      ((1 / ((n : ℝ) + 1) - rationalKernel (b+a/2 + n + 1) τ : ℝ) : ℂ) := by
    rw [poisson_pair ha0 (by positivity) τ]
    push_cast
    congr 2
    ring
  simp_rw [heq]
  rw [show (∑' n : ℕ, ((1 / ((n : ℝ) + 1) -
      rationalKernel (b+a/2+n+1) τ : ℝ) : ℂ)) =
      ((verticalDigamma (b+a/2) τ + Real.eulerMascheroniConstant +
        rationalKernel (b+a/2) τ : ℝ) : ℂ) from hs.tsum_eq]
  push_cast
  ring

theorem poisson_arch {a : ℝ} (ha : 1/2 ≤ a) {κ q : ℕ} [NeZero q]
    (hκ : κ ≤ 1) (hq : 1 ≤ q) (τ : ℝ)
    (hshift : (((1/4 + (κ : ℝ)/2 + a/2 : ℝ) : ℂ) + I*(τ/2 : ℝ)) ∈ Complex.integerComplement) :
    spectralArch κ q (modulate τ (poisson a)) =
      ((verticalDigamma (1/4 + (κ : ℝ)/2 + a/2) τ + Real.log (q/Real.pi) : ℝ) : ℂ) := by
  let k := modulate τ (poisson a)
  let b : ℝ := 1/4 + (κ : ℝ)/2
  have hκ' : (κ : ℝ) ≤ 1 := by exact_mod_cast hκ
  have hb : 0 < b := by unfold b; positivity
  have hb' : b < 1 := by unfold b; linarith
  have hc : Continuous k := by unfold k modulate poisson; fun_prop
  have hi : Integrable k := by
    apply (poisson_integrable ha).mono hc.aestronglyMeasurable
    filter_upwards with u
    exact le_of_eq (norm_modulate _ _ _)
  have hFT := integrable_transform_of_decay (continuousTransform hi) (poisson_decay ha τ)
  have h0 := transformAtZero hc hi (poisson_decay ha τ)
  have harch : Integrable (fun t : ℝ => paperFT k t * archWeight κ q t) := by
    apply ((archWeight_integrable κ q hκ hq).norm.const_mul (2*a*(8+8*τ^2))).mono'
      ((continuousTransform hi).mul (archWeight_continuous κ q hκ hq)).aestronglyMeasurable
    filter_upwards with t
    simp only [Pi.mul_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (show (0 : ℝ) ≤ 1 / (1+t^2) by positivity)]
    rw [← mul_assoc, mul_one_div]
    exact mul_le_mul_of_nonneg_right (poisson_decay ha τ t) (norm_nonneg _)
  have hpoint (t : ℝ) : archWeight κ q t =
      (verticalDigamma b t : ℂ) + (Real.log (q/Real.pi) : ℝ) := by
    unfold archWeight verticalDigamma b
    push_cast
    congr 2
    ring
  have hnorm : Integrable (fun t : ℝ => paperFT k t * (verticalDigamma b t : ℂ)) := by
    convert harch.sub (hFT.mul_const ((Real.log (q/Real.pi) : ℝ) : ℂ)) using 1
    funext t
    rw [Pi.sub_apply, hpoint]
    ring
  have hsep (t : ℝ) : paperFT k t * archWeight κ q t =
      paperFT k t * (verticalDigamma b t : ℂ) + paperFT k t * ((Real.log (q/Real.pi) : ℝ) : ℂ) := by
    rw [hpoint, mul_add]
  change (1/(2*Real.pi):ℂ) * (∫ t : ℝ, paperFT k t * archWeight κ q t) = _
  simp_rw [hsep]
  rw [integral_add hnorm (hFT.mul_const _), integral_mul_const, mul_add, ← mul_assoc, h0]
  change gammaIntegral k b + k 0 * ((Real.log (q/Real.pi) : ℝ) : ℂ) = _
  rw [poisson_gamma ha hb hb' τ hshift, show k 0 = 1 by simp [k, modulate, poisson], one_mul]
  push_cast
  rfl

end
end ChenSections.DirichletPoissonGamma
