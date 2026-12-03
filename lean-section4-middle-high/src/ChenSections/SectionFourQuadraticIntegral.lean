import ChenSections.SectionFourQuadraticMellin

namespace ChenSections.SectionFour.QuadraticMellin
open Real Complex MeasureTheory Set ChenMiddle.Conversion LowerSwitchedProofMellin
open LowerSwitchedProofMellinMoments SharedMoments
noncomputable section

theorem continuous_profile {b : ℝ} (hb : 0<b) : Continuous (fun x => (quadraticProfile b 4 x:ℂ)) := by
  simp_rw [profile_decomposition hb]
  unfold betaWindow weight LowerSwitch.logTruncation
  fun_prop

theorem continuous_transform (b : ℝ) : Continuous (fun t => transform b (critical t)) := by
  unfold transform
  apply (continuous_const.mul continuous_transform_on_line).add (continuous_const.mul _)
  unfold kernel
  apply Continuous.div continuous_const
  · unfold critical; fun_prop
  · intro t
    apply mul_ne_zero <;> intro h <;> have hr := congrArg Complex.re h <;> norm_num [critical] at hr

theorem integrable_transform {b : ℝ} (hb : 43≤b) : Integrable (fun t => transform b (critical t)) := by
  have h : Integrable mellinAbs := by
    have h₀ := integrable_logMoment 0
    change Integrable (fun t : ℝ => mellinAbs t*Real.log (4+|t|)^0) at h₀
    simpa using h₀
  exact h.mono' (continuous_transform b).aestronglyMeasurable (.of_forall (transform_bound hb))

theorem inverse_profile {b x : ℝ} (hb : 43≤b) (hx : 0<x) :
    (1/(2*Real.pi):ℝ) • (∫ t : ℝ,(x:ℂ)^(-critical t)*transform b (critical t)) =
      (quadraticProfile b 4 x:ℂ) := by
  have hb' : 0<b := by linarith
  let f := fun y => (quadraticProfile b 4 y:ℂ)
  have hs : MellinConvergent f (1/2:ℝ) := (profile_transform hb' (by norm_num)).1
  have hline (t : ℝ) : mellin f (critical t)=transform b (critical t) := (profile_transform hb' (by simp)).2
  have hcrit (t : ℝ) : (((1/2:ℝ):ℂ)+(t:ℂ)*I)=critical t := by norm_num [critical]
  have hv : VerticalIntegrable (mellin f) (1/2:ℝ) := by
    change Integrable (fun t : ℝ => mellin f (((1/2:ℝ):ℂ)+(t:ℂ)*I))
    simp_rw [hcrit,hline]
    exact integrable_transform hb
  simpa only [mellinInv,hcrit,smul_eq_mul,hline] using
    mellinInv_mellin_eq (1/2:ℝ) f hx hs hv (continuous_profile hb').continuousAt

theorem inverse_integrable {b x : ℝ} (hb : 43≤b) (hx : 0<x) :
    Integrable (fun t => (x:ℂ)^(-critical t)*transform b (critical t)) := by
  have hct : Continuous (fun t => (x:ℂ)^(-critical t)*transform b (critical t)) := by
    apply Continuous.mul _ (continuous_transform b)
    simp_rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne')]
    unfold critical; fun_prop
  apply ((integrable_transform hb).norm.const_mul (x^(-(1/2):ℝ))).mono' hct.aestronglyMeasurable
  filter_upwards with t
  rw [norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos hx]
  simp [critical]

theorem log_moment {b : ℝ} (hb : 43≤b) (j : ℕ) :
    (∫ t : ℝ, ‖transform b (critical t)‖*Real.log (4+|t|)^j)/(2*Real.pi) ≤
      (∫ t : ℝ, mellinAbs t*Real.log (4+|t|)^j)/(2*Real.pi) := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hpos (t : ℝ) : 0≤Real.log (4+|t|)^j := pow_nonneg (Real.log_nonneg
    (show 1≤4+|t| by linarith [abs_nonneg t])) j
  have hi := integrable_logMoment j
  change Integrable (fun t : ℝ => mellinAbs t*Real.log (4+|t|)^j) at hi
  refine integral_mono_of_nonneg ?_ hi ?_
  · exact .of_forall (fun t => mul_nonneg (norm_nonneg _) (hpos t))
  · exact .of_forall (fun t => mul_le_mul_of_nonneg_right (transform_bound hb t) (hpos t))

theorem normalized_moments {b : ℝ} (hb : 43≤b) :
    (∫ t : ℝ, ‖transform b (critical t)‖)/(2*Real.pi) ≤ 0.255 ∧
    (∫ t : ℝ, ‖transform b (critical t)‖*Real.log (4+|t|))/(2*Real.pi) ≤ 0.511 ∧
    (∫ t : ℝ, ‖transform b (critical t)‖*Real.log (4+|t|)^2)/(2*Real.pi) ≤ 1.15 := by
  obtain ⟨h₀,h₁,h₂⟩ := normalizedMellinMoments
  exact ⟨by simpa using (log_moment hb 0).trans (h₀.le.trans_eq (by norm_num : (255/1000:ℝ)=0.255)),
    by simpa using (log_moment hb 1).trans (h₁.le.trans_eq (by norm_num : (511/1000:ℝ)=0.511)),
    by simpa using (log_moment hb 2).trans (h₂.le.trans_eq (by norm_num : (115/100:ℝ)=1.15))⟩

end
end ChenSections.SectionFour.QuadraticMellin
