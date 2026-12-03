import ChenSections.DirichletGammaIntegral

namespace ChenSections.DirichletGammaIntegral
noncomputable section
open Complex MeasureTheory Zeta23 DirichletLaplaceKernel

theorem integral_even_weight {b : ℝ} (hb : 0<b) :
    (∫ u : ℝ, evenWeight (2*b) u) = (1/(b:ℂ)) := by
  have h := evenWeight_transform_real (a:=2*b) (by positivity) 0
  simp only [paperFT, Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one] at h
  rw [h]
  norm_cast
  field_simp
  ring

theorem integrable_with_even_weight {k : ℝ → ℂ} (hi : Integrable k) {b : ℝ} (hb : 0<b) :
    Integrable (fun u => k u * evenWeight (2*b) u) := by
  apply hi.mul_bdd (c:=1) (show Continuous (evenWeight (2*b)) by unfold evenWeight; fun_prop).aestronglyMeasurable
  exact ae_of_all _ (fun u => by
    simp only [evenWeight, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
      Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (abs_nonneg _))

def centeredPair (k : ℝ → ℂ) (b : ℝ) : ℂ := ∫ u, (k 0-k u) * evenWeight (2*b) u

theorem centeredPair_eq {k : ℝ → ℂ} (hi : Integrable k) {b : ℝ} (hb : 0<b) :
    centeredPair k b = k 0/(b:ℂ) - laplacePair k b := by
  unfold centeredPair laplacePair
  simp_rw [sub_mul]
  rw [integral_sub ((even_weight_integrable (by positivity)).const_mul _) (integrable_with_even_weight hi hb),
    integral_const_mul, integral_even_weight hb]
  ring

theorem laplacePair_regularization {k : ℝ → ℂ} (hi : Integrable k) {m b : ℝ} (hm : 0<m) (hb : 0<b) :
    k 0/(m:ℂ) - laplacePair k (m+b) =
      k 0 * ((b/(m*(m+b)):ℝ):ℂ) + centeredPair k (m+b) := by
  rw [centeredPair_eq hi (add_pos hm hb)]
  push_cast
  have hm' : (m:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm.ne'
  have hmb : (m:ℂ)+(b:ℂ) ≠ 0 := by exact_mod_cast (add_pos hm hb).ne'
  field_simp
  ring

theorem gammaIntegral_regularized_sum {k : ℝ → ℂ} (hk : Continuous k) (hi : Integrable k) {C : ℝ}
    (hc : ∀ t : ℝ, ‖paperFT k t‖ ≤ C/(1+t^2)) {b : ℝ} (hb : 0<b) (hb' : b<1) :
    HasSum (fun n : ℕ => centeredPair k (b+n)) (gammaIntegral k b - (verticalDigamma b 0:ℂ)*k 0) := by
  have hs := gammaSeries hk hi hc hb hb'
  have ht := (((correction_hasSum hb hb' 0).map Complex.ofRealCLM Complex.continuous_ofReal).mul_left (k 0))
  have hzero (a : ℝ) (ha : 0<a) : rationalKernel a 0 = 1/a := by
    unfold rationalKernel
    field_simp
    ring
  have hadd (n : ℕ) : centeredPair k (b + ↑(n+1)) =
      (k 0/((n:ℂ)+1)-laplacePair k ((n:ℝ)+1+b)) - k 0*(correction b n 0:ℂ) := by
    rw [Nat.cast_add, Nat.cast_one, show b + ((n:ℝ)+1) = (n:ℝ)+1+b by ring, centeredPair_eq hi (by positivity)]
    unfold correction
    rw [hzero _ (by positivity)]
    push_cast
    ring
  have hsub := (hs.sub ht).congr_fun hadd
  have hfull := (hasSum_nat_add_iff (f:=fun n : ℕ => centeredPair k (b+n)) 1).mp hsub
  convert hfull using 1
  simp [centeredPair_eq hi hb, totalCorrection, hzero _ hb]
  ring

theorem gammaIntegral_centered {k : ℝ → ℂ} (hk : Continuous k) (hi : Integrable k) {C : ℝ}
    (hc : ∀ t : ℝ, ‖paperFT k t‖ ≤ C/(1+t^2)) {b : ℝ} (hb : 0<b) (hb' : b<1) :
    gammaIntegral k b = (verticalDigamma b 0:ℂ)*k 0 + ∑' n : ℕ, centeredPair k (b+n) := by
  rw [(gammaIntegral_regularized_sum hk hi hc hb hb').tsum_eq]
  ring

end
end ChenSections.DirichletGammaIntegral
