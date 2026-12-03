import ChenSections.IntegratedZetaPerron

namespace ChenSections.UpperSupportProof

open MeasureTheory Complex Set Filter IntegratedZetaPerron
open scoped Topology
noncomputable section

def zeroKernel (ρ s : ℂ) := (1 / (s*(s+1)))*((s-ρ)⁻¹+ρ⁻¹)

def zeroSource (ρ : ℂ) (y : ℝ) : ℂ :=
  (ρ*(ρ+1))⁻¹ * ((Ioc 0 1).indicator (fun t : ℝ => (t:ℂ)^(-ρ)) y -
    (Ioc 0 1).indicator (fun t : ℝ => (t:ℂ)^(1:ℂ)) y)

theorem zero_kernel_mellin (ρ s : ℂ) (hρ : ρ ≠ 0) (hρ1 : ρ+1 ≠ 0)
    (hs0 : 0 < s.re) (hs : ρ.re < s.re) :
    HasMellin (zeroSource ρ) s (zeroKernel ρ s) := by
  have h1 := hasMellin_cpow_Ioc (-ρ) (s:=s) (by simp only [Complex.neg_re]; linarith)
  have h2 := hasMellin_cpow_Ioc (1:ℂ) (s:=s) (by simp only [Complex.one_re]; linarith)
  have hf := hasMellin_sub h1.1 h2.1
  have hg := hasMellin_const_smul hf.1 ((ρ*(ρ+1))⁻¹)
  rw [hf.2,h1.2,h2.2] at hg
  have hs1 : s+1 ≠ 0 := by
    intro he
    have hh := congrArg Complex.re he
    simp only [Complex.add_re,Complex.one_re,Complex.zero_re] at hh
    linarith
  have hsne : s ≠ 0 := by intro he; simp [he] at hs0
  have hsr : s-ρ ≠ 0 := by intro he; rw [sub_eq_zero.mp he] at hs; exact lt_irrefl _ hs
  convert hg using 1
  · rfl
  · unfold zeroKernel
    simp only [smul_eq_mul,← sub_eq_add_neg]
    field_simp [hsne,hs1,hsr,hρ,hρ1]
    ring

theorem zero_kernel_integrable (ρ : ℂ) (hr : ρ.re < 2) :
    Integrable (fun t : ℝ => zeroKernel ρ (perronLine t)) := by
  have hdist (t : ℝ) : 2-ρ.re ≤ ‖perronLine t-ρ‖ := by
    simpa only [Complex.sub_re,perronLine_re] using Complex.re_le_norm (perronLine t-ρ)
  have hn (t : ℝ) : perronLine t-ρ ≠ 0 :=
    norm_pos_iff.mp (lt_of_lt_of_le (by linarith) (hdist t))
  have h0 (t : ℝ) : perronLine t ≠ 0 := by
    intro h
    have hh := congrArg Complex.re h
    norm_num at hh
  have h1 (t : ℝ) : perronLine t+1 ≠ 0 := by
    intro h
    have hh := congrArg Complex.re h
    norm_num [Complex.add_re] at hh
  have hc : Continuous fun t : ℝ => zeroKernel ρ (perronLine t) := by
    unfold zeroKernel
    have hp : Continuous perronLine := by unfold perronLine; fun_prop
    exact (continuous_const.div (hp.mul (hp.add continuous_const)) (fun t => mul_ne_zero (h0 t) (h1 t))).mul
      (((hp.sub continuous_const).inv₀ hn).add continuous_const)
  apply (integrable_inv_one_add_sq.mul_const ((2-ρ.re)⁻¹+‖ρ⁻¹‖)).mono' hc.aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro t
  have hsum : ‖(perronLine t-ρ)⁻¹+ρ⁻¹‖ ≤ (2-ρ.re)⁻¹+‖ρ⁻¹‖ := by
    apply (norm_add_le _ _).trans
    apply add_le_add_left
    rw [norm_inv]
    exact inv_anti₀ (by linarith) (hdist t)
  rw [zeroKernel,norm_mul]
  exact mul_le_mul (perron_kernel_majorant t) hsum (norm_nonneg _) (by positivity)

theorem reciprocal_cpow (x : ℝ) (hx : 0 < x) (s : ℂ) :
    ((x⁻¹:ℝ):ℂ)^(-s) = (x:ℂ)^s := by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (inv_pos.mpr hx).ne'),
    Complex.cpow_def_of_ne_zero (by exact_mod_cast hx.ne'),
    ← Complex.ofReal_log (inv_pos.mpr hx).le, ← Complex.ofReal_log hx.le,Real.log_inv]
  push_cast
  ring_nf

theorem zero_integrand_integrable (ρ : ℂ) (hr : ρ.re < 2) (x : ℝ) (hx : 0 < x) :
    Integrable (fun t : ℝ => (x:ℂ)^(perronLine t+1) * zeroKernel ρ (perronLine t)) := by
  have hp : Continuous perronLine := by unfold perronLine; fun_prop
  have hfac : Continuous (fun t : ℝ => (x:ℂ)^(perronLine t+1)) :=
    (hp.add continuous_const).const_cpow (Or.inl (by exact_mod_cast hx.ne'))
  have hk := zero_kernel_integrable ρ hr
  apply (hk.norm.const_mul (x^(3:ℝ))).mono'
    (hfac.aestronglyMeasurable.mul hk.aestronglyMeasurable)
  apply Filter.Eventually.of_forall
  intro t
  change ‖(x:ℂ)^(perronLine t+1) * zeroKernel ρ (perronLine t)‖ ≤ _
  rw [norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos hx]
  norm_num [Complex.add_re,perronLine_re]

/-- Inversion of one canonical Hadamard factor. The compensating
constant inside the inverse supplies the lower endpoint term -1. -/
theorem zero_inverse (ρ : ℂ) (hρ : ρ ≠ 0) (hρ1 : ρ+1 ≠ 0) (hr : ρ.re < 2)
    (x : ℝ) (hx : 1<x) :
    (1/(2*Real.pi):ℝ) • (∫ t : ℝ, (x:ℂ)^(perronLine t+1) / (perronLine t*(perronLine t+1)) *
      ((perronLine t-ρ)⁻¹+ρ⁻¹)) = ((x:ℂ)^(ρ+1)-1)/(ρ*(ρ+1)) := by
  have hx0 : 0<x := by linarith
  have hy : 0<x⁻¹ := inv_pos.mpr hx0
  have hy1 : x⁻¹<1 := inv_lt_one_of_one_lt₀ hx
  have hline (t : ℝ) := (zero_kernel_mellin ρ (perronLine t) hρ hρ1 (by simp)
    (by simpa only [perronLine_re] using hr)).2
  have hv : VerticalIntegrable (mellin (zeroSource ρ)) (2:ℝ) := by
    change Integrable (fun t : ℝ => mellin (zeroSource ρ) (perronLine t))
    simp_rw [hline]
    exact zero_kernel_integrable ρ hr
  have hsource : ContinuousAt (zeroSource ρ) x⁻¹ := by
    have hcp : ContinuousAt (fun t : ℝ => (t:ℂ)^(-ρ)) x⁻¹ := by
      have hc : ContinuousAt (fun y : ℝ => Complex.exp ((Real.log y:ℂ)*(-ρ))) x⁻¹ := by
        fun_prop (disch := exact hy.ne')
      apply hc.congr
      filter_upwards [Ioi_mem_nhds hy] with t ht
      rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (show 0<t from ht).ne'),
        Complex.ofReal_log (show 0≤t from ht.le)]
    apply ((continuousAt_const (y:=(ρ*(ρ+1))⁻¹)).mul (hcp.sub Complex.continuous_ofReal.continuousAt)).congr
    filter_upwards [Ioo_mem_nhds hy hy1] with y hy'
    simp [zeroSource,show y ∈ Ioc (0:ℝ) 1 from ⟨hy'.1,hy'.2.le⟩]
  have hconv := (zero_kernel_mellin ρ 2 hρ hρ1 (by norm_num) (by simpa using hr)).1
  have hi := mellinInv_mellin_eq (2:ℝ) (zeroSource ρ) hy hconv hv hsource
  change (1/(2*Real.pi):ℝ) •
    (∫ t : ℝ, ((x⁻¹:ℝ):ℂ)^(-perronLine t) • mellin (zeroSource ρ) (perronLine t)) = _ at hi
  simp only [hline,reciprocal_cpow x hx0,smul_eq_mul] at hi
  have hsucc (s : ℂ) : (x:ℂ)^(s+1) = (x:ℂ)*(x:ℂ)^s := by
    have hb : (x:ℂ) ≠ 0 := by exact_mod_cast hx0.ne'
    rw [Complex.cpow_def_of_ne_zero hb,Complex.cpow_def_of_ne_zero hb,
      mul_add,Complex.exp_add,mul_one,Complex.exp_log hb,mul_comm]
  have hrewrite (t : ℝ) : (x:ℂ)^(perronLine t+1)/(perronLine t*(perronLine t+1)) *
      ((perronLine t-ρ)⁻¹+ρ⁻¹) = (x:ℂ)*((x:ℂ)^(perronLine t)*zeroKernel ρ (perronLine t)) := by
    rw [hsucc]
    unfold zeroKernel
    ring
  simp_rw [hrewrite]
  rw [integral_const_mul,← mul_smul_comm,hi,zeroSource]
  simp only [Set.indicator_of_mem (show x⁻¹ ∈ Ioc (0:ℝ) 1 from ⟨hy,hy1.le⟩),Complex.cpow_one]
  rw [reciprocal_cpow x hx0 ρ,Complex.ofReal_inv,hsucc]
  field_simp [show (x:ℂ) ≠ 0 by exact_mod_cast hx0.ne',hρ,hρ1]

end
end ChenSections.UpperSupportProof
