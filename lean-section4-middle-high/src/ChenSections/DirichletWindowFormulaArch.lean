import ChenSections.DirichletWindowFormulaMollifier

namespace ChenSections.DirichletWindowFormula
open MeasureTheory Complex Filter Set Zeta23 Zeta23.ThmE
open scoped Topology FourierTransform
noncomputable section

def archWeight (κ q : ℕ) (t : ℝ) : ℂ :=
  ((Complex.digamma (1/4 + (κ:ℂ)/2 + I*t/2)).re + Real.log (q/Real.pi) : ℝ)

theorem archWeight_eq (κ q : ℕ) [NeZero q] (hκ : κ ≤ 1) (hq : 1 ≤ q) (t : ℝ) :
    archWeight κ q t = logDeriv (archChi q κ) (1/2 + t*I) +
      logDeriv (archChi q κ) (1/2 - t*I) := by
  rw [archChi_bracket q κ hκ hq, GammaChi.muq_eq]
  unfold archWeight GammaChi.absc
  have h : ((↑((1/4:ℝ) + (κ:ℝ)/2):ℂ) + I * ↑(t/2)) =
      1/4 + (κ:ℂ)/2 + I*t/2 := by push_cast; ring
  rw [h]
  congr 1
  field_simp

theorem archWeight_integrable (κ q : ℕ) [NeZero q] (hκ : κ ≤ 1) (hq : 1 ≤ q) :
    Integrable (fun t : ℝ => ((1/(1+t^2):ℝ):ℂ) * archWeight κ q t) := by
  let φ := fun t : ℝ => ((1/(1+t^2):ℝ):ℂ)
  have denominator : Continuous (fun t : ℝ => 1 + t ^ 2) :=
    continuous_const.add (continuous_id.pow 2)
  have reciprocal : Continuous (fun t : ℝ => 1 / (1 + t ^ 2)) :=
    continuous_const.div denominator (fun t => ne_of_gt (by positivity : 0 < (1 : ℝ) + t ^ 2))
  have hφ : Continuous φ := Complex.continuous_ofReal.comp reciprocal
  have hφb (t : ℝ) : ‖φ t‖ ≤ 1/(1+t^2) := by
    unfold φ
    rw [Complex.norm_real, Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  have hi := integrable_mul_logDeriv_archChi_of_decay (q:=q) κ hκ hφ zero_le_one hφb
    (le_refl (1/2:ℝ)) (by norm_num)
  convert hi.add hi.comp_neg using 1
  funext t
  rw [archWeight_eq κ q hκ hq]
  simp [φ, mul_add,sub_eq_add_neg]

theorem smooth_transform_bound {k : ℝ → ℂ} (hk : Integrable k) (n : ℕ) (t : ℝ) :
    ‖paperFT (smooth k n) t‖ ≤ ‖paperFT k t‖ := by
  rw [smooth_transform hk,norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (bump_transform_le_one n t)

theorem continuous_transform {k : ℝ → ℂ} (hk : Integrable k) :
    Continuous (fun t : ℝ => paperFT k t) := by
  simp_rw [EF.paperFT_ofReal_eq_fourier]
  apply (EF.continuous_fourier_of_integrable hk).comp
  fun_prop

theorem archWeight_continuous (κ q : ℕ) [NeZero q] (hκ : κ ≤ 1) (hq : 1 ≤ q) :
    Continuous (archWeight κ q) := by
  have hp : Continuous (fun t : ℝ => logDeriv (archChi q κ) (1/2 + t*I)) := by
    refine continuous_iff_continuousAt.mpr fun t => ?_
    let line := fun u : ℝ => (1:ℂ)/2 + (u:ℂ)*I
    have hline : ContinuousAt line t := (by unfold line; fun_prop : Continuous line).continuousAt
    have hlog : ContinuousAt (logDeriv (archChi q κ)) (line t) :=
      (differentiableAt_logDeriv_archChi q κ (by simp [line] : 0 < (line t).re)).continuousAt
    exact Filter.Tendsto.comp hlog hline
  convert hp.add (hp.comp continuous_neg) using 1
  funext t
  rw [archWeight_eq κ q hκ hq]
  simp [sub_eq_add_neg]

theorem arch_tendsto_of_bounds (κ q : ℕ) [NeZero q] (hκ : κ ≤ 1) (hq : 1 ≤ q)
    {F : ℕ → ℝ → ℂ} {f : ℝ → ℂ} {C : ℝ} (hc : ∀ n, Continuous (F n))
    (hC : ∀ n t, ‖F n t‖ ≤ C/(1+t^2)) (ht : ∀ t, Tendsto (fun n => F n t) atTop (𝓝 (f t))) :
    Tendsto (fun n => ∫ t : ℝ, F n t * archWeight κ q t)
      atTop (𝓝 (∫ t : ℝ, f t * archWeight κ q t)) := by
  refine tendsto_integral_of_dominated_convergence
    (fun t : ℝ => C * ‖((1/(1+t^2):ℝ):ℂ) * archWeight κ q t‖) ?_
    ((archWeight_integrable κ q hκ hq).norm.const_mul C) ?_ ?_
  · intro n
    exact ((hc n).mul (archWeight_continuous κ q hκ hq)).aestronglyMeasurable
  · intro n
    filter_upwards with t
    rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    calc
      _ ≤ C/(1+t^2) * ‖archWeight κ q t‖ :=
        mul_le_mul_of_nonneg_right (hC n t) (norm_nonneg _)
      _ = _ := by ring
  · filter_upwards with t
    exact (ht t).mul_const _

theorem arch_tendsto (κ q : ℕ) [NeZero q] (hκ : κ ≤ 1) (hq : 1 ≤ q) {k : ℝ → ℂ}
    (hk : Continuous k) (hkc : HasCompactSupport k) {C : ℝ}
    (hC : ∀ t : ℝ, ‖paperFT k t‖ ≤ C/(1+t^2)) :
    Tendsto (fun n => ∫ t : ℝ, paperFT (smooth k n) t * archWeight κ q t)
      atTop (𝓝 (∫ t : ℝ, paperFT k t * archWeight κ q t)) := by
  have hi : Integrable k := hk.integrable_of_hasCompactSupport hkc
  exact arch_tendsto_of_bounds κ q hκ hq
    (fun n => continuous_transform ((smooth_contDiff hk n).continuous.integrable_of_hasCompactSupport
      (smooth_compact hkc n))) (fun n t => (smooth_transform_bound hi n t).trans (hC t))
      (smooth_transform_tendsto hi)

end
end ChenSections.DirichletWindowFormula
