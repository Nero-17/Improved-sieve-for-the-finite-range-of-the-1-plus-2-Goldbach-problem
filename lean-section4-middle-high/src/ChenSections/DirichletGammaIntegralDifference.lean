import ChenSections.DirichletGammaIntegralRegularized
import ChenSections.DirichletGammaIntegralDifferenceShape
import ChenSections.DirichletGammaIntegralMoments

namespace ChenSections.DirichletGammaIntegral
noncomputable section
open Complex MeasureTheory Zeta23 DirichletLaplaceKernel Set

theorem centered_difference_bound {x h b m : ℝ} (hx : 0<x) (hh : 0<h) (hlog : 1≤Real.log x)
    (hb : 1/4≤b) (hm : 0<m) :
    ‖centeredPair (difference x h) (m+b)‖ ≤ 1/(2*m^2) := by
  have hx1 : 1 ≤ x := by
    rw [← Real.exp_log hx]
    apply Real.one_le_exp
    linarith
  rw [← absolute_first_moment hm]
  apply norm_integral_le_of_norm_le (absolute_first_moment_integrable hm)
  apply ae_of_all
  intro u
  rw [difference_zero hx1 hh, norm_mul, difference, ← Complex.ofReal_one,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, evenWeight, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  calc
    _ ≤ (|u| * Real.exp (|u|/2)) * Real.exp (-(2*(m+b))*|u|) :=
      mul_le_mul_of_nonneg_right (abs_one_sub_difference hx hh hlog u) (Real.exp_pos _).le
    _ = |u| * Real.exp (|u|/2 + -(2*(m+b))*|u|) := by rw [mul_assoc, Real.exp_add]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
      nlinarith [mul_nonneg (show 0 ≤ b-1/4 by linarith) (abs_nonneg u)])) (abs_nonneg u)

theorem difference_tail_bound {x h b m : ℝ} (hx : 0<x) (hh : 0<h) (hlog : 1≤Real.log x)
    (hb : 1/4≤b) (hb' : b≤1) (hm : 0<m) :
    ‖1/(m:ℂ)-laplacePair (difference x h) (m+b)‖ ≤ (3/2)/m^2 := by
  have hx1 : 1≤x := by
    rw [← Real.exp_log hx]
    exact Real.one_le_exp (by linarith)
  have hreg := laplacePair_regularization (difference_integrable hx hh) hm (show 0<b by linarith)
  rw [difference_zero hx1 hh,one_mul] at hreg
  rw [hreg]
  apply (norm_add_le _ _).trans
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0≤b/(m*(m+b)))]
  have hratio : b/(m*(m+b)) ≤ 1/m^2 := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith [mul_nonneg (sq_nonneg m) (sub_nonneg.mpr hb'),mul_nonneg hm.le (show 0≤b by linarith)]
  have hcent := centered_difference_bound hx hh hlog hb hm
  calc
    _ ≤ 1/m^2 + 1/(2*m^2) := add_le_add hratio hcent
    _ = _ := by ring

theorem difference_zero_pair_bound {x h b : ℝ} (hx : 0<x) (hh : 0<h) (hlog : 1≤Real.log x)
    (hb : 1/4≤b) : ‖laplacePair (difference x h) b‖ ≤ 4+Real.log (x+h) := by
  have hL : 0≤Real.log (x+h) := by linarith [Real.log_le_log hx (show x≤x+h by linarith)]
  let major := fun u : ℝ => ‖evenWeight (1/2) u‖ + (Ioc 0 (Real.log (x+h))).indicator (fun _ : ℝ => (1:ℝ)) u
  have hE := (even_weight_integrable (a:=1/2) (by norm_num)).norm
  have hI : Integrable ((Ioc 0 (Real.log (x+h))).indicator (fun _ : ℝ => (1:ℝ))) :=
    (integrable_indicator_iff measurableSet_Ioc).mpr (integrableOn_const (measure_Ioc_lt_top.ne))
  have hnorm (u : ℝ) : ‖evenWeight (1/2) u‖ = Real.exp (-(1/2)*|u|) := by
    exact (Complex.norm_real _).trans ((Real.norm_eq_abs _).trans (abs_of_pos (Real.exp_pos _)))
  have hJ : (∫ u : ℝ, ‖evenWeight (1/2) u‖) = 4 := by
    simp_rw [hnorm]
    rw [integral_comp_abs (f:=fun u : ℝ => Real.exp (-(1/2)*u)),
      integral_exp_mul_Ioi (by norm_num)]
    norm_num
  have hK : (∫ u : ℝ, major u) = 4+Real.log (x+h) := by
    rw [show major = _ from rfl,integral_add hE hI, hJ,integral_indicator measurableSet_Ioc]
    simp [Real.volume_Ioc, hL]
  rw [← hK]
  apply norm_integral_le_of_norm_le (hE.add hI)
  apply ae_of_all
  intro u
  rw [norm_mul,difference,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (realDifference_nonneg x hh u),
    evenWeight,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  change _ ≤ ‖evenWeight (1/2) u‖ + _
  rw [hnorm]
  by_cases h0 : u≤0
  · rw [indicator_of_notMem (show u∉Ioc 0 (Real.log (x+h)) from fun h => (not_lt_of_ge h0) h.1),add_zero]
    apply (mul_le_mul_of_nonneg_right (realDifference_upper x hh u) (Real.exp_pos _).le).trans
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    rw [abs_of_nonpos h0]
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (show 0≤b by linarith) h0]
  · by_cases hT : u≤Real.log (x+h)
    · rw [indicator_of_mem (show u∈Ioc 0 (Real.log (x+h)) from ⟨lt_of_not_ge h0,hT⟩)]
      apply (mul_le_mul_of_nonneg_right (realDifference_upper x hh u) (Real.exp_pos _).le).trans
      rw [← Real.exp_add]
      have hnn : 0≤u := le_of_lt (lt_of_not_ge h0)
      have he : Real.exp (u/2 + -(2*b)*|u|) ≤ 1 := by
        rw [Real.exp_le_one_iff,abs_of_nonneg hnn]
        nlinarith [mul_nonneg (show 0 ≤ b-1/4 by linarith) hnn]
      linarith [Real.exp_pos (-(1/2)*|u|)]
    · rw [realDifference_right hx hh (le_of_lt (lt_of_not_ge hT)),zero_mul,
        indicator_of_notMem (show u ∉ Ioc 0 (Real.log (x+h)) from fun h => hT h.2),add_zero]
      exact (Real.exp_pos _).le

end
end ChenSections.DirichletGammaIntegral
