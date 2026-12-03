import ChenSections.DirichletWindowFormulaTranslate

namespace ChenSections.DirichletWindowFormula
open MeasureTheory Complex Filter Set Zeta23
open scoped Topology
noncomputable section

def poisson (a u : ℝ) : ℂ := (Real.exp (-a*|u|):ℝ)

def poissonCutoff (a T : ℝ) := shiftSub (-a) (-T) (shiftSub a T (poisson a))

def modulate (τ : ℝ) (f : ℝ → ℂ) (u : ℝ) := f u * Complex.exp (-(I*(τ:ℂ)*(u:ℂ)))

theorem transform_modulate (τ : ℝ) (f : ℝ → ℂ) (t : ℝ) :
    paperFT (modulate τ f) t = paperFT f ((t-τ:ℝ):ℂ) := by
  unfold paperFT modulate
  apply integral_congr_ae
  filter_upwards with u
  rw [mul_assoc,← Complex.exp_add,Complex.ofReal_sub]
  ring_nf

theorem norm_modulate (τ : ℝ) (f : ℝ → ℂ) (u : ℝ) : ‖modulate τ f u‖ = ‖f u‖ := by
  rw [modulate,norm_mul,Complex.norm_exp]
  simp [Complex.mul_re,Complex.mul_im]

theorem poissonCutoff_continuous (a T : ℝ) : Continuous (poissonCutoff a T) :=
  shiftSub_continuous (shiftSub_continuous (by unfold poisson; fun_prop) _ _) _ _

private theorem leftSub_zero (a T u : ℝ) (hu : u ≤ 0) (hu' : u+T ≤ 0) :
    shiftSub a T (poisson a) u = 0 := by
  simp only [shiftSub,poisson,abs_of_nonpos hu,abs_of_nonpos hu',← Complex.ofReal_mul,
    ← Real.exp_add,sub_eq_zero]
  congr 2
  ring

private theorem leftSub_right (a T u : ℝ) (hu : 0 ≤ u) (hu' : 0 ≤ u+T) :
    shiftSub a T (poisson a) u = ((1-Real.exp (-2*a*T))*Real.exp (-a*u):ℝ) := by
  have he : Real.exp (-a*T)*Real.exp (-a*(u+T)) = Real.exp (-2*a*T)*Real.exp (-a*u) := by
    rw [← Real.exp_add,← Real.exp_add]
    congr 1
    ring
  unfold shiftSub poisson
  rw [abs_of_nonneg hu,abs_of_nonneg hu',← Complex.ofReal_mul,he]
  push_cast
  ring

theorem poissonCutoff_compact (a T : ℝ) (hT : 0 ≤ T) : HasCompactSupport (poissonCutoff a T) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -T) (b := T))
  intro u hu
  by_contra h
  apply hu
  change ¬ (-T ≤ u ∧ u ≤ T) at h
  rcases not_and_or.mp h with h | h
  · rw [poissonCutoff,shiftSub,leftSub_zero _ _ _ (by linarith) (by linarith),
      leftSub_zero _ _ _ (by linarith) (by linarith)]
    simp
  · rw [poissonCutoff,shiftSub,leftSub_right _ _ _ (by linarith) (by linarith),
      leftSub_right _ _ _ (by linarith) (by linarith)]
    have he : Real.exp (- -a * -T)*Real.exp (-a*(u + -T)) = Real.exp (-a*u) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [← Complex.ofReal_mul,mul_left_comm (Real.exp (- -a * -T)),he,sub_self]

theorem poissonCutoff_bound {a T : ℝ} (ha : 0 ≤ a) (hT : 0 ≤ T) (u : ℝ) :
    ‖poissonCutoff a T u‖ ≤ 4*Real.exp (-a*|u|) := by
  have hs (b h M : ℝ) (he : b*h = a*T) (hh : |h|=T) (hM : 0 ≤ M) (f : ℝ → ℂ)
      (hf : ∀ v, ‖f v‖ ≤ M*Real.exp (-a*|v|)) (v : ℝ) :
      ‖shiftSub b h f v‖ ≤ (2*M)*Real.exp (-a*|v|) := by
    have hab : |v| ≤ |v+h|+T := by
      calc
        |v| = |(v+h) + -h| := by rw [add_neg_cancel_right]
        _ ≤ |v+h| + |-h| := abs_add_le _ _
        _ = _ := by rw [abs_neg,hh]
    have hex : Real.exp (-b*h) * Real.exp (-a*|v+h|) ≤ Real.exp (-a*|v|) := by
      rw [← Real.exp_add,Real.exp_le_exp,neg_mul,he]
      nlinarith [mul_le_mul_of_nonneg_left hab ha]
    apply (norm_sub_le _ _).trans
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,Real.abs_exp]
    nlinarith [hf v,mul_le_mul_of_nonneg_left (hf (v+h)) (Real.exp_pos (-b*h)).le,
      mul_le_mul_of_nonneg_left hex hM]
  have h0 (v : ℝ) : ‖poisson a v‖ ≤ 1*Real.exp (-a*|v|) := by
    simp only [poisson,Complex.norm_real,Real.norm_eq_abs,Real.abs_exp,one_mul,le_refl]
  have h := hs (-a) (-T) (2*1) (by ring) (by simp [abs_of_nonneg hT]) (by norm_num) _
    (hs a T 1 rfl (abs_of_nonneg hT) zero_le_one _ h0) u
  simpa only [poissonCutoff, (by norm_num : (2:ℝ)*(2*1)=4)] using h

theorem poissonCutoff_transform {a : ℝ} (hi : Integrable (poisson a)) (T t : ℝ) :
    paperFT (poissonCutoff a T) t = shiftFactor a T (-t) * shiftFactor a T t * paperFT (poisson a) t := by
  rw [poissonCutoff, transform_shiftSub (shiftSub_integrable hi _ _),transform_shiftSub hi,mul_assoc]
  have h : shiftFactor (-a) (-T) t = shiftFactor a T (-t) := by unfold shiftFactor; push_cast; ring_nf
  rw [h]

theorem poissonCutoff_tendsto {a : ℝ} (ha : 0 < a) (u : ℝ) :
    Tendsto (fun j : ℕ => poissonCutoff a j u) atTop (𝓝 (poisson a u)) := by
  have hb (v : ℝ) : ‖poisson a v‖ ≤ 1 := by
    rw [poisson,Complex.norm_real,Real.norm_eq_abs,Real.abs_exp]
    exact Real.exp_le_one_iff.mpr (by nlinarith [mul_nonneg ha.le (abs_nonneg v)])
  have hdec : Tendsto (fun n : ℕ => Real.exp (-a*n)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,neg_mul] using Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.const_mul_atTop ha))
  have hz {F : ℕ → ℂ} {M : ℝ} (hM : ∀ n, ‖F n‖ ≤ M) :
      Tendsto (fun n : ℕ => (Real.exp (-a*n):ℂ)*F n) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero (fun _ => norm_nonneg _) _ (show Tendsto (fun n : ℕ => Real.exp (-a*n)*M) _ _ from
      by simpa only [zero_mul] using hdec.mul_const M)
    intro n
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,Real.abs_exp]
    exact mul_le_mul_of_nonneg_left (hM n) (Real.exp_pos _).le
  have hm (n : ℕ) : ‖shiftSub a n (poisson a) (u + -(n:ℝ))‖ ≤ 2 := by
    apply (norm_sub_le _ _).trans
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,Real.abs_exp]
    have h1 : Real.exp (-a*n) ≤ 1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) (Nat.cast_nonneg _))
    have hb' := mul_le_mul h1 (hb (u + -(n:ℝ) + n)) (norm_nonneg _) zero_le_one
    linarith [hb (u + -(n:ℝ))]
  have hfirst : Tendsto (fun n : ℕ => shiftSub a n (poisson a) u) atTop (𝓝 (poisson a u)) := by
    simpa only [shiftSub,sub_zero] using tendsto_const_nhds.sub (hz (fun n : ℕ => hb (u+n)))
  simpa only [poissonCutoff,shiftSub,neg_neg,mul_neg,neg_mul,sub_zero] using hfirst.sub (hz hm)

end
end ChenSections.DirichletWindowFormula
