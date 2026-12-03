import ChenSections.DirichletWindowFormulaMollifier

namespace ChenSections.DirichletWindowFormula
open MeasureTheory Complex Filter Set Zeta23
open scoped Topology
noncomputable section

def shiftSub (b T : ℝ) (f : ℝ → ℂ) (u : ℝ) : ℂ :=
  f u - (Real.exp (-b*T):ℂ)*f (u+T)

def shiftFactor (b T t : ℝ) : ℂ :=
  1 - (Real.exp (-b*T):ℂ)*Complex.exp (-(I*(t:ℂ)*(T:ℂ)))

theorem shiftSub_integrable {f : ℝ → ℂ} (hf : Integrable f) (b T : ℝ) :
    Integrable (shiftSub b T f) := hf.sub ((hf.comp_add_right T).const_mul _)

theorem shiftSub_continuous {f : ℝ → ℂ} (hf : Continuous f) (b T : ℝ) :
    Continuous (shiftSub b T f) := by unfold shiftSub; fun_prop

theorem norm_phase (t u : ℝ) : ‖Complex.exp (I*(t:ℂ)*(u:ℂ))‖ = 1 := by
  simp [Complex.norm_exp,Complex.mul_re,Complex.mul_im]

theorem int_phase {f : ℝ → ℂ} (hf : Integrable f) (t : ℝ) :
    Integrable (fun u : ℝ => f u * Complex.exp (I*(t:ℂ)*(u:ℂ))) :=
  hf.mul_bdd (c:=1) (by fun_prop) (Eventually.of_forall fun u => (norm_phase t u).le)

theorem transform_translate (f : ℝ → ℂ) (T t : ℝ) :
    paperFT (fun u => f (u+T)) t = Complex.exp (-(I*(t:ℂ)*(T:ℂ))) * paperFT f t := by
  unfold paperFT
  rw [← integral_const_mul, ← integral_add_right_eq_self
    (fun u : ℝ => Complex.exp (-(I*(t:ℂ)*(T:ℂ))) * (f u * Complex.exp (I*(t:ℂ)*(u:ℂ)))) T]
  apply integral_congr_ae
  filter_upwards with u
  rw [mul_left_comm,← Complex.exp_add,Complex.ofReal_add]
  congr 2
  ring

theorem transform_shiftSub {f : ℝ → ℂ} (hf : Integrable f) (b T t : ℝ) :
    paperFT (shiftSub b T f) t = shiftFactor b T t * paperFT f t := by
  change (∫ u : ℝ, (f u - (Real.exp (-b*T):ℂ)*f (u+T)) * Complex.exp (I*t*u)) = _
  simp_rw [sub_mul, mul_assoc (↑(Real.exp (-b*T)):ℂ)]
  rw [integral_sub (int_phase hf t) ((int_phase (hf.comp_add_right T) t).const_mul _),
    integral_const_mul]
  change paperFT f t - (Real.exp (-b*T):ℂ) * paperFT (fun u => f (u+T)) t = _
  rw [transform_translate]
  unfold shiftFactor
  ring

theorem shiftFactor_le {b T : ℝ} (hb : 0 ≤ b) (hT : 0 ≤ T) (t : ℝ) :
    ‖shiftFactor b T t‖ ≤ 2 := by
  refine (norm_sub_le _ _).trans ?_
  rw [norm_one,norm_mul,Complex.norm_real,Real.norm_eq_abs,Real.abs_exp,Complex.norm_exp]
  simp only [neg_re,Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,one_mul,mul_zero,neg_zero,Real.exp_zero,mul_one]
  linarith [Real.exp_le_one_iff.mpr (show -b*T ≤ 0 by nlinarith)]

theorem shiftFactor_tendsto {b : ℝ} (hb : 0 < b) (t : ℝ) :
    Tendsto (fun n : ℕ => shiftFactor b n t) atTop (𝓝 1) := by
  have he : Tendsto (fun n : ℕ => Real.exp (-(b*(n:ℝ)))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hb))
  have hz : Tendsto (fun n : ℕ => (Real.exp (-b*n):ℂ) * Complex.exp (-(I*t*(n:ℂ)))) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    convert he using 1
    ext n
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,Real.abs_exp,Complex.norm_exp]
    simp [Complex.mul_re,Complex.mul_im,neg_mul]
  simpa [shiftFactor] using tendsto_const_nhds.sub hz (a:= (1:ℂ))

end
end ChenSections.DirichletWindowFormula
