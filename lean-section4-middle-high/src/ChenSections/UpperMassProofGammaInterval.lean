import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

namespace ChenSections.GammaEstimate

noncomputable section

open Set MeasureTheory Complex

def interpolationError (w : ℂ) (t : ℝ) : ℂ :=
  ((t : ℂ) * (1-t)) / (w*(w+1)*(w+t))

def trapezoidError (w : ℂ) : ℂ := ∫ t in (0:ℝ)..1, interpolationError w t

private theorem addReal_ne {w : ℂ} (hw : 0 < w.re) {t : ℝ} (ht : 0 ≤ t) :
    w + (t:ℂ) ≠ 0 := by
  have : 0 < (w+(t:ℂ)).re := by simpa using add_pos_of_pos_of_nonneg hw ht
  exact fun h => by simp [h] at this

theorem interpolation_identity {w : ℂ} (hw : 0 < w.re) {t : ℝ} (ht : 0 ≤ t) :
    (1-(t:ℂ))/w + (t:ℂ)/(w+1) - 1/(w+t) = interpolationError w t := by
  have hw0 : w ≠ 0 := fun h => by simp [h] at hw
  have hw1 : w+1 ≠ 0 := by simpa using addReal_ne hw (show (0:ℝ)≤1 by norm_num)
  unfold interpolationError
  field_simp [hw0,hw1,addReal_ne hw ht]
  ring

private def scalarMajorant (a t : ℝ) : ℝ :=
  t*(1-t)/(a*(a+1)) * ((1-t)/a + t/(a+1))

theorem norm_interpolation_le {w : ℂ} (hw : 0 < w.re) {t : ℝ} (ht : t ∈ Icc 0 1) :
    ‖interpolationError w t‖ ≤ scalarMajorant w.re t := by
  have hone : 0 < w.re+1 := by linarith
  have ht' : 0 ≤ 1-t := sub_nonneg.mpr ht.2
  have hplus : 0 < w.re+t := add_pos_of_pos_of_nonneg hw ht.1
  have wa : w.re ≤ ‖w‖ := w.re_le_norm
  have wb : w.re+1 ≤ ‖w+1‖ := by simpa using (w+1).re_le_norm
  have wc : w.re+t ≤ ‖w+(t:ℂ)‖ := by simpa using (w+(t:ℂ)).re_le_norm
  have convex : 1/(w.re+t) ≤ (1-t)/w.re + t/(w.re+1) := by
    calc
      _ ≤ (w.re+1-t) / (w.re*(w.re+1)) :=
        (div_le_div_iff₀ hplus (mul_pos hw hone)).2 (by nlinarith [mul_nonneg ht.1 ht'])
      _ = _ := by field_simp [hw.ne',hone.ne']; ring
  have hprod := mul_le_mul (mul_le_mul wa wb hone.le (norm_nonneg _)) wc hplus.le
    (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hnum : 0 ≤ t*(1-t) := mul_nonneg ht.1 ht'
  have hn : ‖(t:ℂ) * (1-t)‖ = t*(1-t) := by
    rw [← show ((t*(1-t):ℝ):ℂ) = (t:ℂ)*(1-t) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnum]
  calc
    _ = t*(1-t) / (‖w‖ * ‖w+1‖ * ‖w+(t:ℂ)‖) := by
      simp only [interpolationError,norm_div,hn,norm_mul]
    _ ≤ t*(1-t) / (w.re*(w.re+1)*(w.re+t)) :=
      div_le_div_of_nonneg_left hnum (by positivity) hprod
    _ = (t*(1-t)/(w.re*(w.re+1))) * (1/(w.re+t)) := by simp only [div_eq_mul_inv,mul_inv_rev]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left convex (div_nonneg hnum (by positivity))

private theorem scalarIntegral {a : ℝ} (ha : 0 < a) :
    (∫ t in (0:ℝ)..1, scalarMajorant a t) = (1/a^2 - 1/(a+1)^2)/12 := by
  let F := fun t : ℝ => ((t^2/2 - 2*t^3/3 + t^4/4)/a + (t^3/3 - t^4/4)/(a+1))/(a*(a+1))
  have hd (t : ℝ) : HasDerivAt F (scalarMajorant a t) t := by
    unfold F scalarMajorant
    convert ((((((hasDerivAt_id t).pow 2).div_const 2).sub
      ((((hasDerivAt_id t).pow 3).const_mul 2).div_const 3)).add
      (((hasDerivAt_id t).pow 4).div_const 4)).div_const a).add
      (((((hasDerivAt_id t).pow 3).div_const 3).sub
      (((hasDerivAt_id t).pow 4).div_const 4)).div_const (a+1)) |>.div_const (a*(a+1)) using 1
    · funext x
      simp only [Pi.add_apply,Pi.sub_apply,Pi.pow_apply,id_eq]
    · simp only [id_eq]
      ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    (show IntervalIntegrable (scalarMajorant a) volume 0 1 from
      (show Continuous (scalarMajorant a) by unfold scalarMajorant; fun_prop).intervalIntegrable _ _)]
  unfold F
  field_simp [ha.ne',show a+1≠0 by linarith]
  ring

theorem norm_trapezoidError_le {w : ℂ} (hw : 0 < w.re) :
    ‖trapezoidError w‖ ≤ (1/w.re^2 - 1/(w.re+1)^2)/12 := by
  have hcont : ContinuousOn (interpolationError w) (Icc 0 1) := by
    unfold interpolationError
    have numerator : ContinuousOn (fun t : ℝ => (t : ℂ) * (1 - t)) (Icc 0 1) := by fun_prop
    have denominator : ContinuousOn (fun t : ℝ => w * (w + 1) * (w + t)) (Icc 0 1) := by fun_prop
    refine numerator.div denominator ?_
    intro t ht
    exact mul_ne_zero (mul_ne_zero (fun h => by simp [h] at hw)
      (by simpa using addReal_ne hw (show (0:ℝ)≤1 by norm_num))) (addReal_ne hw ht.1)
  rw [← scalarIntegral hw]
  apply (intervalIntegral.norm_integral_le_integral_norm (show (0:ℝ)≤1 by norm_num)).trans
  apply intervalIntegral.integral_mono_on (by norm_num)
    (hcont.norm.intervalIntegrable_of_Icc (by norm_num))
    ((show Continuous (scalarMajorant w.re) by unfold scalarMajorant; fun_prop).intervalIntegrable _ _)
  exact fun t ht => norm_interpolation_le hw ht

theorem trapezoid_real_nonneg {a : ℝ} (ha : 0 < a) : 0 ≤ (trapezoidError (a:ℂ)).re := by
  have h (t : ℝ) : interpolationError (a:ℂ) t =
      ((t*(1-t)/(a*(a+1)*(a+t)) : ℝ) : ℂ) := by unfold interpolationError; push_cast; ring
  simp only [trapezoidError,h,intervalIntegral.integral_ofReal,Complex.ofReal_re]
  apply intervalIntegral.integral_nonneg (by norm_num)
  intro t ht
  exact div_nonneg (mul_nonneg ht.1 (sub_nonneg.mpr ht.2))
    (mul_nonneg (mul_nonneg ha.le (by linarith)) (add_nonneg ha.le ht.1))

end
end ChenSections.GammaEstimate
