import ChenSections.DirichletLaplaceKernel
import Zeta23.ExplicitFormula

namespace ChenSections.DirichletGammaIntegral
noncomputable section
open MeasureTheory Real Zeta23 DirichletLaplaceKernel

def realDifference (x h u : ℝ) : ℝ :=
  Real.exp (u/2) * ((max (x+h-Real.exp u) 0 - max (x-Real.exp u) 0)/h)

def difference (x h : ℝ) (u : ℝ) : ℂ := (realDifference x h u : ℂ)

theorem difference_eq (x h u : ℝ) :
    difference x h u = (leftWeight (1/2) (x+h) u - leftWeight (1/2) x u)/(h:ℂ) := by
  unfold difference realDifference leftWeight
  rw [show (1/2:ℝ)*u = u/2 by ring]
  push_cast
  ring

theorem realDifference_nonneg (x : ℝ) {h : ℝ} (hh : 0 < h) (u : ℝ) :
    0 ≤ realDifference x h u := by
  apply mul_nonneg (Real.exp_pos _).le
  apply div_nonneg _ hh.le
  exact sub_nonneg.mpr (max_le_max_right 0 (show x-Real.exp u ≤ x+h-Real.exp u by linarith))

theorem realDifference_upper (x : ℝ) {h : ℝ} (hh : 0 < h) (u : ℝ) :
    realDifference x h u ≤ Real.exp (u/2) := by
  unfold realDifference
  apply mul_le_of_le_one_right (Real.exp_pos _).le
  apply (div_le_one hh).mpr
  have hmax : max (x+h-Real.exp u) 0 ≤ max (x-Real.exp u) 0 + h :=
    max_le (by linarith [le_max_left (x-Real.exp u) 0]) (by linarith [le_max_right (x-Real.exp u) 0])
  linarith

theorem realDifference_left {x h u : ℝ} (hx : 0<x) (hh : 0<h) (hu : u≤Real.log x) :
    realDifference x h u = Real.exp (u/2) := by
  have he := (Real.exp_le_exp.mpr hu).trans_eq (Real.exp_log hx)
  simp only [realDifference,max_eq_left (show 0≤x+h-Real.exp u by linarith),
    max_eq_left (show 0≤x-Real.exp u by linarith)]
  field_simp
  ring

theorem realDifference_right {x h u : ℝ} (hx : 0<x) (hh : 0<h) (hu : Real.log (x+h) ≤ u) :
    realDifference x h u = 0 := by
  have hpos := add_pos hx hh
  have he : x+h ≤ Real.exp u := (Real.exp_log hpos).symm.le.trans (Real.exp_le_exp.mpr hu)
  simp [realDifference,max_eq_right (show x+h-Real.exp u≤0 by linarith),
    max_eq_right (show x-Real.exp u≤0 by linarith)]

theorem abs_one_sub_difference {x h : ℝ} (hx : 0<x) (hh : 0<h) (hlog : 1≤Real.log x) (u : ℝ) :
    |1-realDifference x h u| ≤ |u| *Real.exp (|u|/2) := by
  by_cases hu : u ≤ Real.log x
  · rw [realDifference_left hx hh hu]
    rcases le_total u 0 with h | h
    · have he : Real.exp (u/2) ≤ 1 := (Real.exp_le_one_iff).mpr (by linarith)
      rw [abs_of_nonneg (sub_nonneg.mpr he),abs_of_nonpos h]
      have hbig : 1 ≤ Real.exp (-u/2) := Real.one_le_exp (by linarith)
      nlinarith [Real.add_one_le_exp (u/2),mul_le_mul_of_nonneg_left hbig (show 0≤-u by linarith)]
    · have he : 1 ≤ Real.exp (u/2) := Real.one_le_exp (by linarith)
      rw [abs_of_nonpos (sub_nonpos.mpr he),abs_of_nonneg h]
      have hh' := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(u/2))) (Real.exp_pos (u/2)).le
      rw [Real.exp_neg,inv_mul_cancel₀ (Real.exp_pos _).ne'] at hh'
      nlinarith [mul_nonneg h (Real.exp_pos (u/2)).le]
  · have hu1 : 1 ≤ u := by linarith
    have hu0 : 0 ≤ u := by linarith
    rw [abs_of_nonneg hu0]
    apply le_trans _ (le_mul_of_one_le_left (Real.exp_pos _).le hu1)
    apply abs_le.mpr
    exact ⟨by linarith [realDifference_upper x hh u],
      by linarith [realDifference_nonneg x hh u, Real.one_le_exp (show 0≤u/2 by linarith)]⟩

theorem difference_zero {x h : ℝ} (hx : 1≤x) (hh : 0<h) : difference x h 0 = 1 := by
  unfold difference
  rw [realDifference_left (by linarith) hh (Real.log_nonneg hx)]
  norm_num

theorem difference_continuous (x h : ℝ) : Continuous (difference x h) := by
  unfold difference realDifference
  fun_prop

theorem difference_integrable {x h : ℝ} (hx : 0 < x) (hh : 0 < h) : Integrable (difference x h) := by
  simp_rw [show difference x h = fun u => (leftWeight (1/2) (x+h) u - leftWeight (1/2) x u)/(h:ℂ)
    from funext (difference_eq x h)]
  exact ((leftWeight_integrable (by norm_num) (add_pos hx hh)).sub
    (leftWeight_integrable (by norm_num) hx)).div_const _

theorem difference_transform {x h : ℝ} (hx : 0<x) (hh : 0<h) (t : ℝ) :
    paperFT (difference x h) t =
      (paperFT (leftWeight (1/2) (x+h)) t - paperFT (leftWeight (1/2) x) t)/(h:ℂ) := by
  let phase := fun u : ℝ => Complex.exp (Complex.I*(t:ℂ)*u)
  have hphase (y : ℝ) (hy : 0<y) : Integrable (fun u => leftWeight (1/2) y u*phase u) := by
    apply (leftWeight_integrable (by norm_num) hy).mul_bdd (c:=1)
      (show Continuous phase by unfold phase; fun_prop).aestronglyMeasurable
    filter_upwards with u
    simp [phase,Complex.norm_exp]
  unfold paperFT
  change (∫ u, difference x h u*phase u) = _
  have he (u : ℝ) : difference x h u*phase u =
      (leftWeight (1/2) (x+h) u*phase u-leftWeight (1/2) x u*phase u)/(h:ℂ) := by
    rw [difference_eq]; ring
  simp_rw [he]
  rw [integral_div,integral_sub (hphase _ (add_pos hx hh)) (hphase _ hx)]

theorem difference_decay {x h : ℝ} (hx : 0<x) (hh : 0<h) :
    ∃ C : ℝ, ∀ t : ℝ, ‖paperFT (difference x h) t‖ ≤ C/(1+t^2) := by
  obtain ⟨A,hA⟩ := leftWeight_transform_decay (a:=1/2) (by norm_num) (add_pos hx hh)
  obtain ⟨B,hB⟩ := leftWeight_transform_decay (a:=1/2) (by norm_num) hx
  refine ⟨(A+B)/h,fun t => ?_⟩
  rw [difference_transform hx hh,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hh]
  calc
    _ ≤ (A/(1+t^2) + B/(1+t^2))/h :=
      div_le_div_of_nonneg_right ((norm_sub_le _ _).trans (add_le_add (hA t) (hB t))) hh.le
    _ = _ := by ring

end
end ChenSections.DirichletGammaIntegral
