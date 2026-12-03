import ChenSections.UpperErrorCharacterDifference
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

namespace ChenSections.UpperErrorCharacterDifference

open Real MeasureTheory
open scoped Interval

/-- Frequency bounds for the forward difference of each actual zero term.
The derivative estimate is used below the truncation height. -/
theorem zero_difference_bounds {ρ : ℂ} (hρ : ρ.re=1/2) {x h : ℝ}
    (hx : 0<x) (hh : 0<h) :
    ‖zeroDifference ρ x h‖ ≤ sqrt (x+h)/‖ρ‖ ∧
    ‖zeroDifference ρ x h‖ ≤
      2*(x+h)*sqrt (x+h)/(h*‖ρ‖*‖ρ+1‖) := by
  have hxh : x≤x+h := by linarith
  have hr : ρ≠0 := by
    rintro rfl
    norm_num at hρ
  have hr' : ρ≠-1 := by
    rintro rfl
    norm_num at hρ
  have hx' : 0<x+h := by linarith
  have hsp (t : ℝ) (ht : 0<t) :
      ‖(t:ℂ)^ρ‖=sqrt t := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos ht,hρ,sqrt_eq_rpow]
  constructor
  · have hd (t : ℝ) (ht : t ∈ Set.uIcc x (x+h)) :=
      hasDerivAt_ofReal_cpow_const' (r:=ρ) (by
        rw [Set.uIcc_of_le hxh] at ht
        linarith [ht.1] : t ≠ 0) hr'
    have hi : IntervalIntegrable (fun t : ℝ => (t:ℂ)^ρ) volume x (x+h) := by
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le hxh]
      intro t ht
      have ht0 : 0<t := hx.trans_le ht.1
      exact (Complex.continuousAt_ofReal_cpow_const _ _ (Or.inr ht0.ne')).continuousWithinAt
    have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
    have hm := intervalIntegral.norm_integral_le_of_norm_le_const (a:=x) (b:=x+h)
      (f:=fun t : ℝ => (t:ℂ)^ρ) (C:=sqrt (x+h)) (fun t ht => by
        rw [Set.uIoc_of_le hxh] at ht
        rw [hsp t (hx.trans ht.1)]
        exact sqrt_le_sqrt ht.2)
    rw [he] at hm
    have hrewrite : zeroDifference ρ x h =
        (((x+h:ℝ):ℂ)^(ρ+1)/(ρ+1)-(x:ℂ)^(ρ+1)/(ρ+1))/((h:ℂ)*ρ) := by
      unfold zeroDifference
      simp only [div_eq_mul_inv,mul_inv_rev]
      ring
    rw [hrewrite,norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hh]
    have hrp := norm_pos_iff.mpr hr
    apply (div_le_div_iff₀ (mul_pos hh hrp) hrp).mpr
    have hhm : ‖((x+h:ℝ):ℂ)^(ρ+1)/(ρ+1)-(x:ℂ)^(ρ+1)/(ρ+1)‖ ≤ sqrt (x+h)*h := by
      simpa only [add_sub_cancel_left,abs_of_pos hh,mul_comm] using hm
    nlinarith only [mul_le_mul_of_nonneg_right hhm hrp.le]
  · have hnorm (t : ℝ) (ht : 0<t) :
        ‖(t:ℂ)^(ρ+1)‖=t*sqrt t := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos ht,Complex.add_re,Complex.one_re,hρ,
        Real.rpow_add ht,Real.rpow_one,sqrt_eq_rpow,mul_comm]
    unfold zeroDifference
    rw [norm_div,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hh]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have hn := norm_sub_le (((x+h:ℝ):ℂ)^(ρ+1)) ((x:ℂ)^(ρ+1))
    rw [hnorm x hx,hnorm (x+h) hx'] at hn
    linarith only [hn,mul_le_mul hxh (sqrt_le_sqrt hxh) (sqrt_nonneg x) hx'.le]

end ChenSections.UpperErrorCharacterDifference
