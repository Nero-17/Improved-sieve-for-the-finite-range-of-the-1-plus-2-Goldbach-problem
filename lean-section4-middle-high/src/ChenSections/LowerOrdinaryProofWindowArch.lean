import ChenSections.LowerOrdinaryProofWindowGamma
import ChenSections.DirichletGammaIntegralConductorBase
import ChenSections.DirichletWindowFormulaLaplace

namespace ChenSections.LowerOrdinaryProof
open DirichletLaplaceKernel DirichletGammaIntegral DirichletWindowFormula Complex MeasureTheory Zeta23
noncomputable section

theorem spectralArch_gamma_conductor {k : ℝ → ℂ} (hk : Continuous k) (hi : Integrable k)
    {C : ℝ} (hD : ∀ t : ℝ, ‖paperFT k t‖ ≤ C/(1+t^2)) (f κ : ℕ) (hκ : κ≤1) :
    spectralArch κ f k = gammaIntegral k (1/4+(κ:ℝ)/2) + k 0*(Real.log ((f:ℝ)/Real.pi):ℂ) := by
  have hκ' : (κ:ℝ)≤1 := by exact_mod_cast hκ
  have ha (t : ℝ) : archWeight κ f t =
      ((verticalDigamma (1/4+(κ:ℝ)/2) t + Real.log ((f:ℝ)/Real.pi):ℝ):ℂ) := by
    unfold archWeight verticalDigamma
    push_cast
    have h : 1/4+(κ:ℂ)/2+I*t/2 = 1/4+(κ:ℂ)/2+I*(t/2) := by ring
    rw [h]
  simp only [spectralArch,ha]
  exact gamma_conductor_integral_eq hk hi hD (by positivity) (by linarith) _

theorem quadratic_spectralArch_le {x : ℝ} (hx : 1≤x) {f : ℕ} (hf : 0<f)
    (hlog : Real.log (f:ℝ) ≤ 1000) {κ : ℕ} (hκ : κ≤1) :
    ‖spectralArch κ f (oneSided (3/2) x)‖ ≤ x^2 + 1018*x := by
  have hκ' : (κ:ℝ)≤1 := by exact_mod_cast hκ
  have hx0 : 0<x := by linarith
  have hc : Continuous (leftWeight (3/2) x) := by unfold leftWeight; fun_prop
  change ‖spectralArch κ f (leftWeight (3/2) x)‖ ≤ _
  rw [spectralArch_gamma_conductor hc (leftWeight_integrable (by norm_num) hx0)
    (leftWeight_transform_bound (by norm_num) hx0) f κ hκ]
  apply (norm_add_le ..).trans
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  have hlF := Real.log_nonneg (Nat.one_le_cast.mpr hf)
  have hlπ : |Real.log Real.pi| ≤ 3 := by
    rw [abs_of_nonneg (Real.log_nonneg (by linarith [Real.pi_gt_three]))]
    linarith [Real.log_le_sub_one_of_pos Real.pi_pos,Real.pi_lt_four]
  have hL : |Real.log ((f:ℝ)/Real.pi)| ≤ 1003 := by
    rw [Real.log_div (Nat.cast_ne_zero.mpr hf.ne') Real.pi_ne_zero]
    exact (abs_sub _ _).trans (by rw [abs_of_nonneg hlF]; linarith)
  have hb : 1/4 ≤ 1/4+(κ:ℝ)/2 := le_add_of_nonneg_right (by positivity)
  have hg := quadratic_gamma_bound hx hb (by linarith : 1/4+(κ:ℝ)/2<1)
  have hp := mul_le_mul (left_zero_norm hx) hL (abs_nonneg _) hx0.le
  linarith

end
end ChenSections.LowerOrdinaryProof
