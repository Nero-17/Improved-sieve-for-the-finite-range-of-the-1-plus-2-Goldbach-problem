import ChenSections.EulerGamma
import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.Tactic.Linarith

/-! Estimates for the integrated explicit formula. The elementary tail is
normalized on the same half-line as the prime-product estimate in §3. -/

namespace ChenSections.IntegratedZetaBounds

/-- Mellin kernel for the cutoff underlying the integrated Mangoldt sum. -/
theorem triangular_mellin {s : ℂ} (hs : 0 < s.re) :
    HasMellin ((Set.Ioc 0 1).indicator fun t : ℝ => (1 : ℂ) - t) s
      (1 / (s * (s + 1))) := by
  have ha := hasMellin_cpow_Ioc (0 : ℂ) (s := s) (by simpa using hs)
  have hb := hasMellin_cpow_Ioc (1 : ℂ) (s := s) (by simp; linarith)
  have hsub := hasMellin_sub ha.1 hb.1
  rw [ha.2, hb.2] at hsub
  have hs0 : s ≠ 0 := by
    intro heq
    rw [heq, Complex.zero_re] at hs
    exact (lt_irrefl _ hs)
  have hs1 : s + 1 ≠ 0 := by
    intro heq
    have hreal := congrArg Complex.re heq
    simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at hreal
    linarith
  convert hsub using 1
  · ext t
    by_cases ht : t ∈ Set.Ioc (0 : ℝ) 1 <;> simp [ht]
  · simp only [add_zero]
    field_simp
    ring

theorem zeta_hadamard_mass_numeric :
    2 + Real.eulerMascheroniConstant - Real.log (4 * Real.pi) < 0.0463 := by
  have hpi : (3.14159 : ℝ) < Real.pi := by linarith [Real.pi_gt_d6]
  have ht := Real.sum_range_le_log_div
    (x := (114159 / 514159 : ℝ)) (by norm_num) (by norm_num) 6
  norm_num [Finset.sum_range_succ] at ht
  have hlog := Real.log_lt_log (by norm_num : 0 < (314159 / 200000 : ℝ))
    (show (314159 / 200000 : ℝ) < Real.pi / 2 by linarith)
  have hdecompose : Real.log (4 * Real.pi) = 3 * Real.log 2 + Real.log (Real.pi / 2) := by
    rw [show (4 : ℝ) * Real.pi = 2 ^ 3 * (Real.pi / 2) by ring,
      Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    norm_num
  rw [hdecompose]
  linarith [EulerGamma.gamma_bounds.2, Real.log_two_gt_d9]

/-- The logarithmic derivative of the entire completion at zero. -/
theorem completed_zeta_logDeriv_zero :
    (logDeriv (fun s : ℂ => (1/2) * (s * (s-1)) * completedRiemannZeta₀ s + 1/2) 0).re =
      (Real.log (4 * Real.pi) - Real.eulerMascheroniConstant) / 2 - 1 := by
  have hd : HasDerivAt
      (fun s : ℂ => (1/2) * (s * (s-1)) * completedRiemannZeta₀ s + 1/2)
      (-completedRiemannZeta₀ 0 / 2) 0 := by
    have hlinear : HasDerivAt (fun s : ℂ => s - 1) 1 0 :=
      (hasDerivAt_id (0 : ℂ)).sub_const 1
    have hquad : HasDerivAt (fun s : ℂ => (1/2) * (s * (s-1))) (-1/2) 0 := by
      convert ((hasDerivAt_id (0 : ℂ)).mul hlinear).const_mul (1/2) using 1
      · rfl
      · change (-1/2 : ℂ) = (1/2) * (1 * (0-1) + 0 * 1)
        ring
    have hc := (differentiable_completedZeta₀ (0 : ℂ)).hasDerivAt
    convert (hquad.mul hc).add_const (1/2) using 1
    norm_num
    ring
  rw [logDeriv_apply, hd.deriv]
  have hlog : Complex.log (4 * (Real.pi : ℂ)) = (Real.log (4 * Real.pi) : ℂ) := by
    rw [Complex.ofReal_log (by positivity : 0 ≤ 4 * Real.pi)]
    push_cast
    rfl
  have hcancel : -completedRiemannZeta₀ 0 / 2 /
      ((1/2 : ℂ) * (0 * (0-1)) * completedRiemannZeta₀ 0 + 1/2) =
      -completedRiemannZeta₀ 0 := by ring
  rw [hcancel, Complex.neg_re, completedRiemannZeta₀_zero, hlog]
  norm_num [Complex.add_re, Complex.sub_re, Complex.div_ofNat_re]
  ring

theorem zero_mass_of_hadamard_at_zero {ι : Type*} (zeros : ι → ℂ)
    (hcritical : ∀ i, (zeros i).re = 1/2)
    (hconvergence : Summable (fun i => ((zeros i)⁻¹).re))
    (hcancel : (logDeriv (fun s : ℂ => (1/2) * (s * (s-1)) * completedRiemannZeta₀ s + 1/2) 0).re +
      ∑' i, ((zeros i)⁻¹).re = 0) :
    HasSum (fun i => (‖zeros i‖ ^ 2)⁻¹)
      (2 + Real.eulerMascheroniConstant - Real.log (4 * Real.pi)) := by
  have hterm : (fun i => (‖zeros i‖ ^ 2)⁻¹) = fun i => 2 * ((zeros i)⁻¹).re := by
    funext i
    rw [Complex.inv_re, hcritical i, ← Complex.sq_norm, div_eq_mul_inv]
    ring
  have hvalue : 2 * (∑' i, ((zeros i)⁻¹).re) =
      2 + Real.eulerMascheroniConstant - Real.log (4 * Real.pi) := by
    rw [completed_zeta_logDeriv_zero] at hcancel
    linarith
  rw [hterm, ← hvalue]
  exact hconvergence.hasSum.mul_left 2

theorem elementary_tail_bound {x : ℝ} (hx : 18 ≤ x) :
    1 / (2 * x * (1 - x⁻¹ ^ 2)) ≤ 0.0004 * x ^ (3 / 2 : ℝ) := by
  have hx0 : 0 < x := by linarith
  have hinv : x⁻¹ ≤ (1 / 18 : ℝ) := by
    simpa [one_div] using (one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 18) hx)
  have hinv0 : 0 ≤ x⁻¹ := by positivity
  have hsq : x⁻¹ ^ 2 ≤ (1 / 18 : ℝ) ^ 2 := by gcongr
  have hgap : 35 / 36 ≤ 1 - x⁻¹ ^ 2 := by linarith
  have hdenom : (35 : ℝ) ≤ 2 * x * (1 - x⁻¹ ^ 2) := calc
    35 = (2 * 18) * (35/36 : ℝ) := by norm_num
    _ ≤ (2*x) * (1 - x⁻¹ ^ 2) :=
      mul_le_mul (by linarith) hgap (by norm_num) (by positivity)
  have hroot : (4 : ℝ) ≤ Real.sqrt x := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
    exact Real.sqrt_le_sqrt (by linarith)
  have hpower : x ^ (3 / 2 : ℝ) = x * Real.sqrt x := by
    rw [show (3 / 2 : ℝ) = 1 + 1/2 by norm_num,
      Real.rpow_add hx0, Real.rpow_one, Real.sqrt_eq_rpow]
  have hpowerLower : 72 ≤ x ^ (3 / 2 : ℝ) := by
    rw [hpower]
    calc
      72 = 18 * (4 : ℝ) := by norm_num
      _ ≤ x * Real.sqrt x := mul_le_mul hx hroot (by norm_num) (by positivity)
  have htail := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 35) hdenom
  linarith

theorem norm_le_norm_add_one_of_critical_line {zero : ℂ} (hzero : zero.re = 1/2) :
    ‖zero‖ ≤ ‖zero + 1‖ := by
  have hsquares : ‖zero‖ ^ 2 ≤ ‖zero + 1‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, add_zero, hzero]
    nlinarith
  nlinarith [norm_nonneg zero, norm_nonneg (zero + 1)]

theorem integrated_zero_sum_bound {ι : Type*} (zeros : ι → ℂ)
    (hcritical : ∀ i, (zeros i).re = 1/2)
    (hmass : HasSum (fun i => (‖zeros i‖ ^ 2)⁻¹)
      (2 + Real.eulerMascheroniConstant - Real.log (4 * Real.pi)))
    {x : ℝ} (hx : 0 < x) :
    Summable (fun i => (x : ℂ) ^ (zeros i + 1) / (zeros i * (zeros i + 1))) ∧
    ‖∑' i, (x : ℂ) ^ (zeros i + 1) / (zeros i * (zeros i + 1))‖ ≤
      0.0463 * x ^ (3 / 2 : ℝ) := by
  have hp : 0 ≤ x ^ (3 / 2 : ℝ) := Real.rpow_nonneg hx.le _
  have hpointwise (i : ι) :
      ‖(x : ℂ) ^ (zeros i + 1) / (zeros i * (zeros i + 1))‖ ≤
        x ^ (3 / 2 : ℝ) * (‖zeros i‖ ^ 2)⁻¹ := by
    have hz : zeros i ≠ 0 := by
      intro heq
      have h := hcritical i
      rw [heq, Complex.zero_re] at h
      norm_num at h
    have hn : 0 < ‖zeros i‖ := norm_pos_iff.mpr hz
    have hdenom : ‖zeros i‖ ^ 2 ≤ ‖zeros i‖ * ‖zeros i + 1‖ := by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_left (norm_le_norm_add_one_of_critical_line (hcritical i)) hn.le
    rw [norm_div, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx]
    have hres : (zeros i + 1).re = 3/2 := by norm_num [Complex.add_re, hcritical i]
    rw [hres, div_eq_mul_inv]
    apply mul_le_mul_of_nonneg_left _ hp
    exact (inv_le_inv₀ ((sq_pos_of_pos hn).trans_le hdenom) (sq_pos_of_pos hn)).mpr hdenom
  have hmajor := hmass.summable.mul_left (x ^ (3 / 2 : ℝ))
  have hs : Summable (fun i => (x : ℂ) ^ (zeros i + 1) / (zeros i * (zeros i + 1))) :=
    Summable.of_norm_bounded hmajor hpointwise
  have hnorm : Summable (fun i => ‖(x : ℂ) ^ (zeros i + 1) / (zeros i * (zeros i + 1))‖) := by
    refine Summable.of_norm_bounded hmajor fun i => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    exact hpointwise i
  refine ⟨hs, (norm_tsum_le_tsum_norm hnorm).trans ?_⟩
  calc
    _ ≤ ∑' i, x ^ (3 / 2 : ℝ) * (‖zeros i‖ ^ 2)⁻¹ :=
      hnorm.tsum_le_tsum hpointwise hmajor
    _ = x ^ (3 / 2 : ℝ) * (2 + Real.eulerMascheroniConstant - Real.log (4 * Real.pi)) := by
      rw [tsum_mul_left, hmass.tsum_eq]
    _ ≤ 0.0463 * x ^ (3 / 2 : ℝ) := by
      rw [mul_comm (0.0463 : ℝ)]
      exact mul_le_mul_of_nonneg_left zeta_hadamard_mass_numeric.le hp

theorem integrated_bound_of_zero_and_tail_bounds {x error : ℝ} {zeroSum : ℂ}
    (hx : 18 ≤ x) (hzero : ‖zeroSum‖ ≤ 0.0463 * x ^ (3 / 2 : ℝ))
    (htail : ‖(error : ℂ) + zeroSum‖ ≤ 1 / (2*x*(1-x⁻¹^2))) :
    |error| < 0.047 * x ^ (3 / 2 : ℝ) := by
  have hx0 : 0 < x := by linarith
  have hxpower : 0 < x ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hx0 _
  have hnorm : |error| ≤ ‖(error : ℂ) + zeroSum‖ + ‖zeroSum‖ := by
    simpa [Complex.norm_real, Real.norm_eq_abs] using
      (norm_sub_le ((error : ℂ) + zeroSum) zeroSum)
  have hb := elementary_tail_bound hx
  linarith

end ChenSections.IntegratedZetaBounds
