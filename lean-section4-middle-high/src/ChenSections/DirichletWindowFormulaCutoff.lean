import ChenSections.DirichletWindowFormulaTranslate

namespace ChenSections.DirichletWindowFormula
open MeasureTheory Complex Filter Set Zeta23
open scoped Topology
noncomputable section

def oneSided (a x u : ℝ) : ℂ := (Real.exp (a*u) * max (x-Real.exp u) 0 : ℝ)

def cutoff (a x T : ℝ) := shiftSub a T (shiftSub (a+1) T (oneSided a x))

theorem oneSided_continuous (a x : ℝ) : Continuous (oneSided a x) := by
  unfold oneSided
  fun_prop

theorem oneSided_left (a x u : ℝ) (hx : 0 < x) (hu : u ≤ Real.log x) :
    oneSided a x u = (x * Real.exp (a*u) - Real.exp ((a+1)*u) : ℝ) := by
  unfold oneSided
  rw [max_eq_left (sub_nonneg.mpr ((Real.exp_le_exp.mpr hu).trans_eq (Real.exp_log hx)))]
  congr 1
  rw [add_mul,one_mul,Real.exp_add]
  ring

theorem oneSided_right (a x u : ℝ) (hx : 0 < x) (hu : Real.log x ≤ u) :
    oneSided a x u = 0 := by
  have h := (Real.exp_log hx).symm.le.trans (Real.exp_le_exp.mpr hu)
  simp [oneSided,max_eq_right (sub_nonpos.mpr h)]

theorem cutoff_continuous (a x T : ℝ) : Continuous (cutoff a x T) :=
  shiftSub_continuous (shiftSub_continuous (oneSided_continuous a x) _ _) _ _

private theorem damp_exp (b T u : ℝ) :
    Real.exp (-b*T) * Real.exp (b*(u+T)) = Real.exp (b*u) := by
  rw [← Real.exp_add]
  congr 1
  ring

private theorem shift_left (a x T u : ℝ) (hx : 0 < x) (hT : 0 ≤ T)
    (hu : u+T ≤ Real.log x) :
    shiftSub (a+1) T (oneSided a x) u =
      (x * (1-Real.exp (-T)) * Real.exp (a*u) : ℝ) := by
  rw [shiftSub, oneSided_left _ _ _ hx (by linarith), oneSided_left _ _ _ hx hu]
  push_cast
  have he : Real.exp (-(a+1)*T) * Real.exp (a*(u+T)) = Real.exp (-T) * Real.exp (a*u) := by
    rw [← Real.exp_add,← Real.exp_add]
    congr 1
    ring
  have hc := damp_exp (a+1) T u
  norm_cast
  linear_combination hc - x*he

theorem cutoff_left (a x T u : ℝ) (hx : 0 < x) (hT : 0 ≤ T)
    (hu : u ≤ Real.log x - 2*T) : cutoff a x T u = 0 := by
  unfold cutoff
  rw [shiftSub,shift_left _ _ _ _ hx hT (by linarith),shift_left _ _ _ _ hx hT (by linarith)]
  push_cast
  norm_cast
  linear_combination -(x*(1-Real.exp (-T)))*(damp_exp a T u)

theorem cutoff_right (a x T u : ℝ) (hx : 0 < x) (hT : 0 ≤ T)
    (hu : Real.log x ≤ u) : cutoff a x T u = 0 := by
  simp [cutoff,shiftSub,oneSided_right _ _ _ hx hu,oneSided_right a x (u+T) hx (by linarith),
    oneSided_right a x (u+T+T) hx (by linarith)]

theorem cutoff_compact (a x T : ℝ) (hx : 0 < x) (hT : 0 ≤ T) :
    HasCompactSupport (cutoff a x T) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a:=Real.log x-2*T) (b:=Real.log x))
  intro u hu
  exact ⟨le_of_not_ge fun h => hu (cutoff_left a x T u hx hT h),
    le_of_not_ge fun h => hu (cutoff_right a x T u hx hT h)⟩

theorem cutoff_value_eventually (a x u : ℝ) (hx : 0 < x) :
    ∀ᶠ n : ℕ in atTop, cutoff a x n u = oneSided a x u := by
  obtain ⟨m,hm⟩ := exists_nat_ge (Real.log x-u)
  filter_upwards [eventually_ge_atTop m] with n hn
  have hn' : (m:ℝ) ≤ n := by exact_mod_cast hn
  simp [cutoff,shiftSub,oneSided_right a x (u+n) hx (by linarith),
    oneSided_right a x (u+n+n) hx (by linarith [Nat.cast_nonneg (α:=ℝ) n])]

theorem cutoff_transform {a x : ℝ} (hi : Integrable (oneSided a x)) (T t : ℝ) :
    paperFT (cutoff a x T) t = shiftFactor a T t * shiftFactor (a+1) T t *
      paperFT (oneSided a x) t := by
  rw [cutoff,transform_shiftSub (shiftSub_integrable hi _ _),transform_shiftSub hi,mul_assoc]

theorem cutoff_norm (a x T u : ℝ) (hx : 0 ≤ x) (hT : 0 ≤ T) :
    ‖cutoff a x T u‖ ≤ (4*x) * Real.exp (a*u) := by
  have h0 (v : ℝ) : ‖oneSided a x v‖ ≤ x * Real.exp (a*v) := by
    unfold oneSided
    rw [Complex.norm_real,Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (le_max_right _ _)),mul_comm]
    exact mul_le_mul_of_nonneg_right (max_le (by linarith [Real.exp_pos v]) hx) (Real.exp_pos _).le
  have hs (b A : ℝ) (hb : a ≤ b) (hA : 0 ≤ A) (f : ℝ → ℂ)
      (hf : ∀ v, ‖f v‖ ≤ A * Real.exp (a*v)) (v : ℝ) :
      ‖shiftSub b T f v‖ ≤ (2*A) * Real.exp (a*v) := by
    have he : Real.exp (-b*T) * Real.exp (a*(v+T)) ≤ Real.exp (a*v) := by
      rw [← Real.exp_add,Real.exp_le_exp]
      nlinarith [mul_nonneg (sub_nonneg.mpr hb) hT]
    have h' := mul_le_mul_of_nonneg_left (hf (v+T)) (Real.exp_pos (-b*T)).le
    have h'' := mul_le_mul_of_nonneg_left he hA
    apply (norm_sub_le _ _).trans
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,Real.abs_exp]
    nlinarith [hf v]
  calc
    _ ≤ (2*(2*x))*Real.exp (a*u) := hs a (2*x) (le_refl _) (by positivity) _
      (hs (a+1) x (by linarith) hx _ h0) u
    _ = _ := by ring

end
end ChenSections.DirichletWindowFormula
