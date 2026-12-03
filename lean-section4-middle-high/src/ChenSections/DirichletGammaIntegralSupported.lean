import ChenSections.DirichletGammaIntegralRegularized

namespace ChenSections.DirichletGammaIntegral
noncomputable section
open MeasureTheory Set Complex Zeta23 DirichletLaplaceKernel

theorem supported_gamma_series {k : ℝ → ℂ} (hk : Continuous k) (hi : Integrable k) {C : ℝ}
    (hc : ∀ t : ℝ, ‖paperFT k t‖ ≤ C/(1+t^2)) {b L : ℝ} (hb : 0<b) (hb' : b<1)
    (hL : 0<L) (hs : Function.support k ⊆ Ici L) :
    HasSum (fun n : ℕ => -laplacePair k (b+n)) (gammaIntegral k b) := by
  have h0 : k 0=0 := by
    by_contra h
    exact (not_le_of_gt hL) (hs h)
  have hsum := gammaIntegral_regularized_sum hk hi hc hb hb'
  rw [h0,mul_zero,sub_zero] at hsum
  refine hsum.congr_fun (fun n => ?_)
  rw [centeredPair_eq hi (by positivity),h0,zero_div,zero_sub]

theorem supported_laplace_pair_positive {k : ℝ → ℂ} {L : ℝ} (hL : 0<L)
    (hs : Function.support k ⊆ Ici L) (a : ℝ) :
    laplacePair k a = ∫ u : ℝ, k u * (Real.exp (-(2*a)*u):ℂ) := by
  apply integral_congr_ae
  apply ae_of_all
  intro u
  by_cases hu : k u = 0
  · simp [hu]
  · simp only [evenWeight, abs_of_nonneg (hL.le.trans (hs hu))]

theorem supported_gamma_series_positive {k : ℝ → ℂ} (hk : Continuous k) (hi : Integrable k) {C : ℝ}
    (hc : ∀ t : ℝ, ‖paperFT k t‖ ≤ C/(1+t^2)) {b L : ℝ} (hb : 0<b) (hb' : b<1)
    (hL : 0<L) (hs : Function.support k ⊆ Ici L) :
    HasSum (fun n : ℕ => -(∫ u : ℝ, k u * (Real.exp (-(2*(b+n))*u):ℂ))) (gammaIntegral k b) := by
  simpa only [supported_laplace_pair_positive hL hs] using supported_gamma_series hk hi hc hb hb' hL hs

theorem supported_laplace_bound {k : ℝ → ℂ} (hi : Integrable k) {L a H : ℝ}
    (hL : 0<L) (ha : 0<a) (hs : Function.support k ⊆ Ici L)
    (hH : (∫ u : ℝ, ‖k u‖) ≤ H) : ‖laplacePair k a‖ ≤ H*Real.exp (-(2*a)*L) := by
  calc
    _ ≤ ∫ u : ℝ, ‖k u‖*Real.exp (-(2*a)*L) := by
      apply norm_integral_le_of_norm_le (hi.norm.mul_const _)
      apply ae_of_all
      intro u
      rw [norm_mul]
      by_cases hu : k u = 0
      · simp [hu]
      · have hLu : L ≤ u := hs hu
        rw [evenWeight, Complex.norm_real, Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),
          abs_of_nonneg (hL.le.trans hLu)]
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hLu (by linarith))
    _ ≤ _ := by rw [integral_mul_const]; exact mul_le_mul_of_nonneg_right hH (Real.exp_pos _).le

theorem supported_gamma_bound {k : ℝ → ℂ} (hk : Continuous k) (hi : Integrable k) {C : ℝ}
    (hc : ∀ t : ℝ, ‖paperFT k t‖ ≤ C/(1+t^2)) {b L H : ℝ} (hb : 1/4≤b) (hb' : b<1)
    (hL : 0<L) (hs : Function.support k ⊆ Ici L) (hH : (∫ u : ℝ, ‖k u‖) ≤ H) :
    ‖gammaIntegral k b‖ ≤ H*Real.exp (-L/2)/(1-Real.exp (-2*L)) := by
  have hnon : 0 ≤ H := (integral_nonneg (fun t => norm_nonneg (k t))).trans hH
  have hratio : Real.exp (-2*L) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hgeom := (hasSum_geometric_of_lt_one (Real.exp_pos _).le hratio).mul_left (H*Real.exp (-L/2))
  have hsum := supported_gamma_series hk hi hc (show 0<b by linarith) hb' hL hs
  rw [div_eq_mul_inv]
  apply le_of_tendsto' hsum.tendsto_sum_nat.norm
  intro N
  apply (norm_sum_le _ _).trans
  apply le_trans (b:=∑ n ∈ Finset.range N, H*Real.exp (-L/2)*Real.exp (-2*L)^n)
  · apply Finset.sum_le_sum
    intro n _
    rw [norm_neg]
    apply (supported_laplace_bound hi hL (show 0<b+(n:ℝ) by positivity) hs hH).trans
    rw [mul_assoc, ←Real.exp_nat_mul, ←Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ hnon
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg (show 0≤b-1/4 by linarith) hL.le]
  · rw [← hgeom.tsum_eq]
    exact hgeom.summable.sum_le_tsum (Finset.range N) (fun n _ => by positivity)

end
end ChenSections.DirichletGammaIntegral
