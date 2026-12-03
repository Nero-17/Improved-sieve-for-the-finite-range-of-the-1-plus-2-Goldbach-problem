import ChenSections.IntegratedZetaPerron
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.NumberTheory.LSeries.Dirichlet

namespace ChenSections.IntegratedZetaPerron

open Complex MeasureTheory

private theorem cpow_real_log {x : ℝ} (hx : 0 < x) (s : ℂ) :
    (x : ℂ) ^ s = Complex.exp ((Real.log x : ℂ) * s) := by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hx.ne'), Complex.ofReal_log hx.le]

private theorem cpow_ratio {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (s : ℂ) :
    (((y / x : ℝ) : ℂ) ^ (-s)) = (x : ℂ) ^ s / (y : ℂ) ^ s := by
  rw [cpow_real_log (div_pos hy hx), cpow_real_log hx, cpow_real_log hy,
    Real.log_div hy.ne' hx.ne', ← Complex.exp_sub]
  push_cast
  congr 1
  ring

private theorem cpow_succ {x : ℝ} (hx : 0 < x) (s : ℂ) :
    (x : ℂ) ^ (s+1) = (x : ℂ) * (x : ℂ) ^ s := by
  rw [cpow_real_log hx, mul_add, Complex.exp_add, cpow_real_log hx, mul_one,
    ← Complex.ofReal_exp, Real.exp_log hx, mul_comm]

private noncomputable def dirichletIntegrand (x : ℝ) (coefficients : ℕ → ℂ) (n : ℕ) (t : ℝ) : ℂ :=
  (x : ℂ) ^ (perronLine t + 1) * LSeries.term coefficients (perronLine t) n *
    (1 / (perronLine t * (perronLine t + 1)))

private theorem dirichletIntegrand_split {x : ℝ} (hx : 0 < x) (coefficients : ℕ → ℂ)
    {n : ℕ} (hn : n ≠ 0) (t : ℝ) :
    dirichletIntegrand x coefficients n t =
      ((x : ℂ) * coefficients n) * ((((n : ℝ) / x : ℝ) : ℂ) ^ (-perronLine t) *
        (1 / (perronLine t * (perronLine t + 1)))) := by
  have hnpos : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  rw [dirichletIntegrand, LSeries.term_of_ne_zero hn, cpow_succ hx, cpow_ratio hx hnpos]
  push_cast
  ring

private theorem dirichletIntegrand_integrable {x : ℝ} (hx : 0 < x)
    (coefficients : ℕ → ℂ) (n : ℕ) : Integrable (dirichletIntegrand x coefficients n) := by
  change Integrable (fun t => dirichletIntegrand x coefficients n t)
  rcases eq_or_ne n 0 with rfl | hn
  · simp [dirichletIntegrand]
  · simp_rw [dirichletIntegrand_split hx coefficients hn]
    exact (perron_integrand_integrable (div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)) hx)).const_mul _

private theorem dirichletIntegrand_norm {x : ℝ} (hx : 0 < x)
    (coefficients : ℕ → ℂ) (n : ℕ) (t : ℝ) :
    ‖dirichletIntegrand x coefficients n t‖ =
      (x ^ (3 : ℝ) * ‖LSeries.term coefficients 2 n‖) *
        ‖(1 : ℂ) / (perronLine t * (perronLine t + 1))‖ := by
  simp only [dirichletIntegrand, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx,
    Complex.add_re, Complex.one_re, perronLine_re, LSeries.norm_term_eq]
  norm_num

private theorem dirichletIntegrand_integral {x : ℝ} (hx : 0 < x)
    (coefficients : ℕ → ℂ) {n : ℕ} (hn : n ≠ 0) :
    (1 / (2 * Real.pi) : ℝ) • (∫ t : ℝ, dirichletIntegrand x coefficients n t) =
      ((max (x - (n : ℝ)) 0 : ℝ) : ℂ) * coefficients n := by
  have hnpos : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  simp_rw [dirichletIntegrand_split hx coefficients hn]
  rw [integral_const_mul, ← mul_smul_comm, invert_triangle (div_pos hnpos hx)]
  have hscale : x * max (1 - (n : ℝ) / x) 0 = max (x - (n : ℝ)) 0 := by
    by_cases hnx : (n : ℝ) ≤ x
    · rw [max_eq_left (sub_nonneg.mpr hnx), max_eq_left
        (sub_nonneg.mpr ((div_le_one hx).mpr hnx))]
      field_simp
    · rw [max_eq_right (sub_nonpos.mpr (le_of_not_ge hnx)), max_eq_right
        (sub_nonpos.mpr ((one_le_div hx).mpr (le_of_not_ge hnx))), mul_zero]
  rw [mul_right_comm, ← Complex.ofReal_mul, hscale]

/-- Perron's absolutely convergent integral for one integrated Dirichlet sum. -/
theorem dirichlet_perron {x : ℝ} (hx : 0 < x) (coefficients : ℕ → ℂ)
    (hcoefficients : LSeriesSummable coefficients (2 : ℂ)) :
    (1 / (2 * Real.pi) : ℝ) • (∫ t : ℝ,
      (x : ℂ) ^ (perronLine t + 1) * LSeries coefficients (perronLine t) *
        (1 / (perronLine t * (perronLine t + 1)))) =
      ∑ n ∈ (Finset.range ⌈x⌉₊).erase 0, ((x : ℂ) - n) * coefficients n := by
  let support := (Finset.range ⌈x⌉₊).erase 0
  have hnormSeries : Summable (fun n => ‖LSeries.term coefficients (2 : ℂ) n‖) :=
    summable_norm_iff.mpr hcoefficients
  have hintegrals : Summable (fun n => ∫ t : ℝ, ‖dirichletIntegrand x coefficients n t‖) := by
    simp_rw [dirichletIntegrand_norm hx, integral_const_mul]
    exact (hnormSeries.mul_left (x ^ (3 : ℝ))).mul_right _
  have hseries (t : ℝ) :
      (x : ℂ) ^ (perronLine t + 1) * LSeries coefficients (perronLine t) *
        (1 / (perronLine t * (perronLine t + 1))) = ∑' n, dirichletIntegrand x coefficients n t := by
    simp only [LSeries, dirichletIntegrand, tsum_mul_left, tsum_mul_right]
  simp_rw [hseries]
  rw [← integral_tsum_of_summable_integral_norm (dirichletIntegrand_integrable hx coefficients) hintegrals]
  rw [tsum_eq_sum (s := support), Finset.smul_sum]
  · refine Finset.sum_congr rfl fun n hn => ?_
    have hnp := Finset.mem_erase.mp hn
    have hnx : (n : ℝ) < x := Nat.lt_ceil.mp (Finset.mem_range.mp hnp.2)
    rw [dirichletIntegrand_integral hx coefficients hnp.1,
      max_eq_left (sub_nonneg.mpr hnx.le), Complex.ofReal_sub, Complex.ofReal_natCast]
  · intro n hn
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [dirichletIntegrand]
    · have hxn : x ≤ (n : ℝ) := Nat.ceil_le.mp (not_lt.mp fun hlt =>
        hn (Finset.mem_erase.mpr ⟨hn0, Finset.mem_range.mpr hlt⟩))
      have hz := dirichletIntegrand_integral hx coefficients hn0
      rw [max_eq_right (sub_nonpos.mpr hxn), Complex.ofReal_zero, zero_mul] at hz
      exact (smul_eq_zero.mp hz).resolve_left (by positivity)

/-- The weighted sum in §3 equals the Perron integral of the actual logarithmic derivative. -/
theorem integrated_mangoldt_perron {x : ℝ} (hx : 0 < x) :
    (1 / (2 * Real.pi) : ℝ) • (∫ t : ℝ,
      (x : ℂ) ^ (perronLine t + 1) * (-logDeriv riemannZeta (perronLine t)) *
        (1 / (perronLine t * (perronLine t + 1)))) =
      ((∑ n ∈ Finset.range ⌈x⌉₊, (x - (n : ℝ)) * ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) := by
  let coefficients : ℕ → ℂ := fun n => (ArithmeticFunction.vonMangoldt n : ℂ)
  have hconv : LSeriesSummable coefficients (2 : ℂ) :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt (by norm_num)
  have hlog (t : ℝ) : LSeries coefficients (perronLine t) =
      -logDeriv riemannZeta (perronLine t) := by
    simpa only [logDeriv_apply, neg_div] using
      (ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div
        (by simp : (1 : ℝ) < (perronLine t).re))
  have hp := dirichlet_perron hx coefficients hconv
  simp_rw [hlog] at hp
  rw [hp]
  calc
    _ = ∑ n ∈ Finset.range ⌈x⌉₊, ((x : ℂ) - n) * coefficients n := by
      apply Finset.sum_subset (Finset.erase_subset _ _)
      intro n hn hne
      have hn0 : n = 0 := by
        by_contra hz
        exact hne (Finset.mem_erase.mpr ⟨hz, hn⟩)
      simp [coefficients, hn0]
    _ = _ := by
      simp only [coefficients, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_sub,
        Complex.ofReal_natCast]

end ChenSections.IntegratedZetaPerron
