import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open MeasureTheory Real Set

namespace ChenSections.MiddleRevised

theorem exponential_truncated_integrable {rate cutoff : ℝ} (ratePos : 0 < rate) (cutoffNonneg : 0 ≤ cutoff) :
    IntegrableOn (fun v => exp (-rate * v) * min v cutoff) (Ioi (0 : ℝ)) := by
  have majorant := (integrableOn_exp_mul_Ioi (neg_neg_of_pos ratePos) 0).const_mul cutoff
  have continuousIntegrand : Continuous (fun v : ℝ => exp (-rate * v) * min v cutoff) := by fun_prop
  refine majorant.mono' continuousIntegrand.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with v hv
  have vNonneg : 0 ≤ v := hv.le
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (exp_pos _).le (le_min vNonneg cutoffNonneg))]
  calc
    _ ≤ exp (-rate * v) * cutoff := mul_le_mul_of_nonneg_left (min_le_right _ _) (exp_pos _).le
    _ = _ := mul_comm _ _

private theorem exponential_firstMoment_primitive {rate v : ℝ} (ratePos : 0 < rate) :
    HasDerivAt (fun s => -((rate * s + 1) * exp (-rate * s)) / rate^2) (exp (-rate * v) * v) v := by
  have linear : HasDerivAt (fun s : ℝ => rate * s + 1) rate v := by
    simpa using ((hasDerivAt_id v).const_mul rate).add_const 1
  have exponential : HasDerivAt (fun s : ℝ => exp (-rate * s)) (exp (-rate * v) * (-rate)) v := by
    simpa using ((hasDerivAt_id v).const_mul (-rate)).exp
  have derivative := ((linear.mul exponential).neg).div_const (rate^2)
  have value : -(rate * exp (-rate * v) + (rate * v + 1) * (exp (-rate * v) * (-rate))) /
      rate^2 = exp (-rate * v) * v := by
    field_simp [ratePos.ne']
    ring
  simpa only [Pi.neg_apply, Pi.mul_apply, value] using derivative

/-- An exponentially weighted first moment stopped at the radial cutoff. -/
theorem exponential_truncated_integral {rate cutoff : ℝ} (ratePos : 0 < rate) (cutoffNonneg : 0 ≤ cutoff) :
    (∫ v in Ioi (0 : ℝ), exp (-rate * v) * min v cutoff) = (1 - exp (-rate * cutoff)) / rate^2 := by
  have integrable := exponential_truncated_integrable ratePos cutoffNonneg
  have split := intervalIntegral.integral_interval_add_Ioi integrable (integrable.mono_set (Ioi_subset_Ioi cutoffNonneg))
  have initial : (∫ v in 0..cutoff, exp (-rate * v) * min v cutoff) =
      -((rate * cutoff + 1) * exp (-rate * cutoff)) / rate^2 + 1 / rate^2 := by
    calc
      _ = ∫ v in 0..cutoff, exp (-rate * v) * v := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le cutoffNonneg]
        intro v hv
        simp only [min_eq_left hv.2]
      _ = _ := by
        have continuousIntegrand : Continuous (fun v : ℝ => exp (-rate * v) * v) := by fun_prop
        have value := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le cutoffNonneg
          (fun v _ => (exponential_firstMoment_primitive (v := v) ratePos).continuousAt.continuousWithinAt)
          (fun v _ => exponential_firstMoment_primitive (v := v) ratePos)
          (continuousIntegrand.intervalIntegrable 0 cutoff)
        simpa only [mul_zero, exp_zero, zero_add, one_mul, sub_eq_add_neg, neg_div, neg_neg] using value
  have tail : (∫ v in Ioi cutoff, exp (-rate * v) * min v cutoff) =
      (exp (-rate * cutoff) / rate) * cutoff := by
    calc
      _ = ∫ v in Ioi cutoff, exp (-rate * v) * cutoff := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro v hv
        simp only [min_eq_right (show cutoff < v from hv).le]
      _ = _ := by rw [integral_mul_const, integral_exp_mul_Ioi (neg_neg_of_pos ratePos), neg_div_neg_eq]
  rw [← split, initial, tail]
  field_simp [ratePos.ne']
  ring

/-- The first truncated radial moment before the quartic correction. -/
theorem radial_base_truncated (cutoff : ℝ) (cutoffNonneg : 0 ≤ cutoff) :
    6 * (∫ v in Ioi (0 : ℝ), (exp (-2 * v) - exp (-3 * v)) * min v cutoff) =
      5 / 6 - 3 * exp (-2 * cutoff) / 2 + 2 * exp (-3 * cutoff) / 3 := by
  simp_rw [sub_mul]
  rw [integral_sub (exponential_truncated_integrable (by norm_num : (0 : ℝ) < 2) cutoffNonneg)
    (exponential_truncated_integrable (by norm_num : (0 : ℝ) < 3) cutoffNonneg),
    exponential_truncated_integral (by norm_num : (0 : ℝ) < 2) cutoffNonneg,
    exponential_truncated_integral (by norm_num : (0 : ℝ) < 3) cutoffNonneg]
  ring

private theorem exponential_secondMoment {rate : ℝ} (ratePos : 0 < rate) :
    (∫ v in Ioi (0 : ℝ), v^2 * exp (-rate * v)) = 2 / rate^3 := by
  have value := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 3) (r := rate) (by norm_num) ratePos
  norm_num [Real.Gamma_add_one, neg_mul] at value
  calc
    _ = ∫ v in Ioi (0 : ℝ), v^2 * exp (-(rate * v)) := by simp_rw [neg_mul]
    _ = _ := by simpa only [div_eq_mul_inv, mul_comm] using value

private theorem exponential_secondMoment_integrable {rate : ℝ} (ratePos : 0 < rate) :
    IntegrableOn (fun v => v^2 * exp (-rate * v)) (Ioi (0 : ℝ)) := by
  by_contra notIntegrable
  have zero := integral_undef notIntegrable
  rw [exponential_secondMoment ratePos] at zero
  exact (show (2 : ℝ) / rate^3 ≠ 0 by positivity) zero

/-- The second radial moment before the quartic correction. -/
theorem radial_base_secondMoment :
    6 * (∫ v in Ioi (0 : ℝ), v^2 * (exp (-2 * v) - exp (-3 * v))) = 19 / 18 := by
  simp_rw [mul_sub]
  rw [integral_sub (exponential_secondMoment_integrable (by norm_num : (0 : ℝ) < 2))
      (exponential_secondMoment_integrable (by norm_num : (0 : ℝ) < 3)),
    exponential_secondMoment (by norm_num : (0 : ℝ) < 2),
    exponential_secondMoment (by norm_num : (0 : ℝ) < 3)]
  norm_num

#print axioms radial_base_truncated
#print axioms radial_base_secondMoment

end ChenSections.MiddleRevised
