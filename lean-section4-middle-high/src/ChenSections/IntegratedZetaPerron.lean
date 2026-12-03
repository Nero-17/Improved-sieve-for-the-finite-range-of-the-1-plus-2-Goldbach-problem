import ChenSections.IntegratedZetaBounds
import Mathlib.Analysis.MellinInversion
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

namespace ChenSections.IntegratedZetaPerron

open Complex MeasureTheory Set
open scoped Topology

noncomputable def triangle (x : ℝ) : ℂ :=
  (Ioc (0 : ℝ) 1).indicator (fun t : ℝ => (1 : ℂ) - t) x

theorem triangle_eq_max {x : ℝ} (hx : 0 < x) :
    triangle x = (max (1-x) 0 : ℝ) := by
  by_cases hx1 : x ≤ 1
  · simp [triangle, show x ∈ Ioc (0 : ℝ) 1 from ⟨hx, hx1⟩,
      max_eq_left (sub_nonneg.mpr hx1)]
  · simp [triangle, show x ∉ Ioc (0 : ℝ) 1 from fun h => hx1 h.2,
      max_eq_right (sub_nonpos.mpr (le_of_not_ge hx1))]

theorem triangle_continuousAt {x : ℝ} (hx : 0 < x) : ContinuousAt triangle x := by
  have hcontinuous : Continuous (fun y : ℝ => ((max (1-y) 0 : ℝ) : ℂ)) := by fun_prop
  apply hcontinuous.continuousAt.congr
  filter_upwards [Ioi_mem_nhds hx] with y hy
  exact (triangle_eq_max hy).symm

def perronLine (t : ℝ) : ℂ := 2 + (t : ℂ) * I

@[simp] theorem perronLine_re (t : ℝ) : (perronLine t).re = 2 := by simp [perronLine]

theorem perron_kernel_majorant (t : ℝ) :
    ‖(1 : ℂ) / (perronLine t * (perronLine t + 1))‖ ≤ (1 + t^2)⁻¹ := by
  have hfirst : 1 + t^2 ≤ ‖perronLine t‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    norm_num [perronLine, pow_two]
  have hsecond : 1 + t^2 ≤ ‖perronLine t + 1‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    norm_num [perronLine, pow_two]
  have hpositive : 0 ≤ 1+t^2 := by positivity
  have hfirst' := Real.sqrt_le_sqrt hfirst
  have hsecond' := Real.sqrt_le_sqrt hsecond
  rw [Real.sqrt_sq (norm_nonneg _)] at hfirst' hsecond'
  have hprod := mul_le_mul hfirst' hsecond' (Real.sqrt_nonneg _) (norm_nonneg _)
  rw [← sq, Real.sq_sqrt hpositive] at hprod
  rw [one_div, norm_inv, norm_mul]
  exact inv_anti₀ (by positivity) hprod

theorem perron_kernel_integrable :
    Integrable (fun t : ℝ => (1 : ℂ) / (perronLine t * (perronLine t + 1))) := by
  have hcontinuous : Continuous fun t : ℝ => (1 : ℂ) / (perronLine t * (perronLine t + 1)) := by
    apply Continuous.div continuous_const
    · unfold perronLine
      fun_prop
    · intro t
      apply mul_ne_zero <;> intro heq <;>
        have hre := congrArg Complex.re heq <;> norm_num [perronLine] at hre
  exact integrable_inv_one_add_sq.mono' hcontinuous.aestronglyMeasurable
    (Filter.Eventually.of_forall perron_kernel_majorant)

theorem invert_triangle {x : ℝ} (hx : 0 < x) :
    (1 / (2 * Real.pi) : ℝ) •
      (∫ t : ℝ, (x : ℂ) ^ (-perronLine t) * (1 / (perronLine t * (perronLine t + 1)))) =
      (max (1-x) 0 : ℝ) := by
  have hline (t : ℝ) : mellin triangle (perronLine t) = 1 / (perronLine t * (perronLine t + 1)) :=
    (IntegratedZetaBounds.triangular_mellin (by simp : 0 < (perronLine t).re)).2
  have hv : VerticalIntegrable (mellin triangle) (2 : ℝ) := by
    change Integrable (fun t : ℝ => mellin triangle (perronLine t))
    simp_rw [hline]
    exact perron_kernel_integrable
  have hconv : MellinConvergent triangle (2 : ℝ) :=
    (IntegratedZetaBounds.triangular_mellin (by norm_num : 0 < (2 : ℂ).re)).1
  have hinv := mellinInv_mellin_eq (2 : ℝ) triangle hx hconv hv (triangle_continuousAt hx)
  change (1 / (2 * Real.pi) : ℝ) •
    (∫ t : ℝ, (x : ℂ) ^ (-perronLine t) • mellin triangle (perronLine t)) = triangle x at hinv
  simpa only [smul_eq_mul, hline, triangle_eq_max hx] using hinv

theorem perron_integrand_integrable {x : ℝ} (hx : 0 < x) : Integrable
    (fun t : ℝ => (x : ℂ) ^ (-perronLine t) * (1 / (perronLine t * (perronLine t + 1)))) := by
  have hbase : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hcontinuous : Continuous
      (fun t : ℝ => (x : ℂ) ^ (-perronLine t) * (1 / (perronLine t * (perronLine t + 1)))) := by
    simp_rw [Complex.cpow_def_of_ne_zero hbase]
    unfold perronLine
    apply Continuous.mul (by fun_prop)
    apply Continuous.div continuous_const (by fun_prop)
    intro t
    apply mul_ne_zero <;> intro heq <;>
      have hre := congrArg Complex.re heq <;> norm_num at hre
  apply (perron_kernel_integrable.norm.const_mul (x ^ (-2 : ℝ))).mono' hcontinuous.aestronglyMeasurable
  filter_upwards with t
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx, Complex.neg_re, perronLine_re]

theorem finite_weighted_perron (support : Finset ℕ) (a : ℕ → ℝ)
    (hsupport : ∀ n ∈ support, 0 < n) {x : ℝ} (hx : 0 < x) :
    (1 / (2 * Real.pi) : ℝ) • (∫ t : ℝ,
      ∑ n ∈ support, ((x * a n : ℝ) : ℂ) * (((n : ℝ) / x : ℝ) : ℂ) ^ (-perronLine t) *
        (1 / (perronLine t * (perronLine t + 1)))) =
      ((∑ n ∈ support, max (x-(n : ℝ)) 0 * a n : ℝ) : ℂ) := by
  have hintegrable (n : ℕ) (hn : n ∈ support) : Integrable (fun t : ℝ =>
      ((x * a n : ℝ) : ℂ) * (((n : ℝ) / x : ℝ) : ℂ) ^ (-perronLine t) *
        (1 / (perronLine t * (perronLine t + 1)))) := by
    simpa only [mul_assoc] using
      (perron_integrand_integrable (div_pos (Nat.cast_pos.mpr (hsupport n hn)) hx)).const_mul
        ((x * a n : ℝ) : ℂ)
  rw [integral_finsetSum support hintegrable, Finset.smul_sum, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  simp only [mul_assoc]
  rw [integral_const_mul, ← mul_smul_comm]
  rw [invert_triangle (div_pos (Nat.cast_pos.mpr (hsupport n hn)) hx), ← Complex.ofReal_mul]
  congr 1
  by_cases hnx : (n : ℝ) ≤ x
  · rw [max_eq_left (sub_nonneg.mpr hnx), max_eq_left
      (sub_nonneg.mpr ((div_le_one hx).mpr hnx))]
    field_simp
  · rw [max_eq_right (sub_nonpos.mpr (le_of_not_ge hnx)), max_eq_right
      (sub_nonpos.mpr ((one_le_div hx).mpr (le_of_not_ge hnx)))]
    ring

end ChenSections.IntegratedZetaPerron
