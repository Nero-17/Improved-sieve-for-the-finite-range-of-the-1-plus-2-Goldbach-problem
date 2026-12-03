import ChenSections.DirichletGammaIntegralPair

namespace ChenSections.DirichletGammaIntegral
noncomputable section
open Complex MeasureTheory Zeta23

def gammaIntegral (k : ℝ → ℂ) (b : ℝ) : ℂ :=
  (1/(2*Real.pi):ℂ) * ∫ t : ℝ, paperFT k t * (verticalDigamma b t:ℂ)

/-- The regularized Gamma sum converges unconditionally, also for noncompact
test functions with integrable Fourier transforms of quadratic decay. -/
theorem gammaSeries {k : ℝ → ℂ} (hk : Continuous k) (hi : Integrable k) {C : ℝ}
    (hc : ∀ t : ℝ, ‖paperFT k t‖ ≤ C/(1+t^2)) {b : ℝ} (hb : 0 < b) (hb' : b < 1) :
    HasSum (fun n : ℕ => k 0 / ((n:ℂ)+1) - laplacePair k ((n:ℝ)+1+b))
      (gammaIntegral k b + (Real.eulerMascheroniConstant:ℂ)*k 0 + laplacePair k b) := by
  let F := fun t : ℝ => paperFT k t
  let c := (1/(2*Real.pi):ℂ)
  have hcont : Continuous F := continuousTransform hi
  have hfi : Integrable F := integrable_transform_of_decay hcont hc
  have hz : c * (∫ t, F t) = k 0 := transformAtZero hk hi hc
  have hp (a : ℝ) (ha : 0 < a) :
      c * (∫ t, F t * (rationalKernel a t:ℂ)) = laplacePair k a := pairedKernel hk hi hc ha
  have hint : Integrable (fun t => F t * (totalCorrection b t:ℂ)) := by
    apply (integrable_correction_majorant hcont hc hb hb').mono'
      (hcont.mul (Complex.continuous_ofReal.comp (continuous_totalCorrection hb))).aestronglyMeasurable
    filter_upwards with t
    have hnn := (correction_hasSum hb hb' t).nonneg (fun n => correction_nonneg hb n t)
    simp [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hnn]
  have hterm (n : ℕ) : c * (∫ t, F t * (correction b n t:ℂ)) =
      k 0 / ((n:ℂ)+1) - laplacePair k ((n:ℝ)+1+b) := by
    have he : (fun t => F t * (correction b n t:ℂ)) =
        fun t => F t * (1/((n:ℂ)+1)) - F t * (rationalKernel ((n:ℝ)+1+b) t:ℂ) := by
      funext t
      unfold correction
      push_cast
      ring
    rw [he,integral_sub (hfi.mul_const _) (integrable_kernel_mul hfi (by positivity)),
      integral_mul_const,← hz,← hp _ (by positivity)]
    ring
  have he : (fun t => F t * (verticalDigamma b t:ℂ)) = fun t =>
      (F t * (totalCorrection b t:ℂ) - F t * (Real.eulerMascheroniConstant:ℂ)) -
        F t * (rationalKernel b t:ℂ) := by
    funext t
    unfold totalCorrection
    push_cast
    ring
  have hId : gammaIntegral k b + (Real.eulerMascheroniConstant:ℂ)*k 0 + laplacePair k b =
      c * (∫ t, F t * (totalCorrection b t:ℂ)) := by
    change c * (∫ t, F t * (verticalDigamma b t:ℂ)) + _ + _ = _
    have hs1 : (∫ t, (F t*(totalCorrection b t:ℂ)-F t*(Real.eulerMascheroniConstant:ℂ)) -
          F t*(rationalKernel b t:ℂ)) =
        (∫ t, F t*(totalCorrection b t:ℂ)-F t*(Real.eulerMascheroniConstant:ℂ)) -
          ∫ t, F t*(rationalKernel b t:ℂ) :=
      integral_sub (hint.sub (hfi.mul_const _)) (integrable_kernel_mul hfi hb)
    have hs2 : (∫ t, F t*(totalCorrection b t:ℂ)-F t*(Real.eulerMascheroniConstant:ℂ)) =
        (∫ t, F t*(totalCorrection b t:ℂ)) - ∫ t, F t*(Real.eulerMascheroniConstant:ℂ) :=
      integral_sub hint (hfi.mul_const _)
    rw [he,hs1,hs2,integral_mul_const,← hz,← hp _ hb]
    ring
  rw [hId]
  exact ((integrated_correction hcont hc hb hb').mul_left c).congr_fun (fun n => (hterm n).symm)

/-- Physical-space expansion of the real digamma part of the Weil integral.
The prime-independent correction pairs each harmonic term with an even
exponential of the matching rate; the index n starts at zero in Lean. -/
theorem gammaIntegral_eq {k : ℝ → ℂ} (hk : Continuous k) (hi : Integrable k) {C : ℝ}
    (hc : ∀ t : ℝ, ‖paperFT k t‖ ≤ C/(1+t^2)) {b : ℝ} (hb : 0 < b) (hb' : b < 1) :
    gammaIntegral k b =
      -(Real.eulerMascheroniConstant : ℂ)*k 0 - laplacePair k b +
        ∑' n : ℕ, (k 0 / ((n:ℂ)+1) - laplacePair k ((n:ℝ)+1+b)) := by
  rw [(gammaSeries hk hi hc hb hb').tsum_eq]
  ring

end
end ChenSections.DirichletGammaIntegral
