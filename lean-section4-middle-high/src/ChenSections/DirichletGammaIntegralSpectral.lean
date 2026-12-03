import ChenSections.DirichletGammaIntegralConductor
import ChenSections.DirichletWindowFormulaLaplace

namespace ChenSections.DirichletGammaIntegral
noncomputable section
open Complex MeasureTheory Zeta23 Zeta23.ThmE DirichletWindowFormula DirichletLaplaceKernel

theorem archWeight_vertical (κ q : ℕ) (t : ℝ) : archWeight κ q t =
    ((verticalDigamma (1/4+(κ:ℝ)/2) t + Real.log ((q:ℝ)/Real.pi):ℝ):ℂ) := by
  have he : (↑((1/4:ℝ)+(κ:ℝ)/2):ℂ) + I*↑(t/2) = 1/4+(κ:ℂ)/2+I*t/2 := by push_cast; ring
  simp only [archWeight, verticalDigamma, he]

theorem spectralArch_eq {k : ℝ → ℂ} (hk : Continuous k) (hi : Integrable k) {C : ℝ}
    (hc : ∀ t : ℝ, ‖paperFT k t‖ ≤ C/(1+t^2)) {κ : ℕ} (hκ : κ≤1) (q : ℕ) :
    spectralArch κ q k = gammaIntegral k (1/4+(κ:ℝ)/2) + k 0*(Real.log ((q:ℝ)/Real.pi):ℂ) := by
  unfold spectralArch
  simp_rw [archWeight_vertical]
  have hκ' : (κ:ℝ) ≤ 1 := by exact_mod_cast hκ
  exact gamma_conductor_integral_eq hk hi hc (by positivity) (by linarith) _

theorem spectralArch_difference {κ q : ℕ} (hκ : κ≤1) {x h : ℝ} (hx : 0<x) (hh : 0<h) :
    (spectralArch κ q (oneSided (1/2) (x+h))-spectralArch κ q (oneSided (1/2) x))/(h:ℂ) =
      spectralArch κ q (difference x h) := by
  have hκ' : (κ:ℝ) ≤ 1 := by exact_mod_cast hκ
  have hi (y : ℝ) (hy : 0<y) : Integrable (fun t : ℝ => paperFT (leftWeight (1/2) y) t * archWeight κ q t) := by
    obtain ⟨C,hC⟩ := leftWeight_transform_decay (a:=1/2) (by norm_num) hy
    have hk := leftWeight_integrable (a:=1/2) (by norm_num) hy
    have hF := integrable_transform_of_decay (continuousTransform hk) hC
    simp_rw [archWeight_vertical, Complex.ofReal_add, mul_add]
    exact (integrable_digamma_mul hk hC (by positivity) (by linarith)).add (hF.mul_const _)
  unfold spectralArch
  simp_rw [difference_transform hx hh]
  have he (t : ℝ) : (paperFT (leftWeight (1/2) (x+h)) t - paperFT (leftWeight (1/2) x) t)/(h:ℂ)*archWeight κ q t =
      (paperFT (leftWeight (1/2) (x+h)) t*archWeight κ q t - paperFT (leftWeight (1/2) x) t*archWeight κ q t)/(h:ℂ) := by ring
  simp_rw [he]
  rw [integral_div,integral_sub (hi _ (add_pos hx hh)) (hi _ hx)]
  change (_*(∫ t : ℝ, paperFT (leftWeight (1/2) (x+h)) t*archWeight κ q t) -
    _*(∫ t : ℝ, paperFT (leftWeight (1/2) x) t*archWeight κ q t))/_ = _
  ring

theorem spectralArch_difference_bound {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hq : 1<q) {x h : ℝ} (hx : 0<x) (hh : 0<h) (hlog : 1≤Real.log x) :
    ‖(spectralArch (parity χ) q (oneSided (1/2) (x+h)) -
        spectralArch (parity χ) q (oneSided (1/2) x))/(h:ℂ)‖ ≤
      10*(1+Real.log q+Real.log (x+h)) := by
  rw [spectralArch_difference (parity_le_one' χ) hx hh]
  unfold spectralArch
  simp_rw [archWeight_vertical]
  have hκ : ((parity χ):ℝ)≤1 := by exact_mod_cast parity_le_one' χ
  exact gamma_conductor_difference_integral_bound hx hh hlog (by exact_mod_cast hq.le)
    (by linarith [Nat.cast_nonneg (α:=ℝ) (parity χ)]) (by linarith)

end
end ChenSections.DirichletGammaIntegral
