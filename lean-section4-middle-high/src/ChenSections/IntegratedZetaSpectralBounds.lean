import ChenSections.IntegratedZetaPerron
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import Mathlib.MeasureTheory.Integral.DominatedConvergence

namespace ChenSections.IntegratedZetaPerron

open Complex MeasureTheory
open scoped NNReal ENNReal

noncomputable def spectralTerm (x : ℝ) (ρ : ℂ) (t : ℝ) : ℂ :=
  (x : ℂ) ^ (perronLine t + 1) /
    (ρ * (perronLine t + 1) * (perronLine t - ρ))

noncomputable def verticalProfile (t : ℝ) : ℝ :=
  1 / (max 1 |t| * Real.sqrt (max 1 |t|))

noncomputable def spectralMass (ρ : ℂ) : ℝ :=
  1 / (‖ρ‖ * Real.sqrt (‖ρ‖ / 2))

theorem spectralMass_eq {ρ : ℂ} (hρ : ρ ≠ 0) :
    spectralMass ρ = Real.sqrt 2 * ‖ρ⁻¹‖ ^ (3/2 : ℝ) := by
  have hnorm : 0 < ‖ρ‖ := norm_pos_iff.mpr hρ
  have hpower : ‖ρ‖ ^ (3/2 : ℝ) = ‖ρ‖ * Real.sqrt ‖ρ‖ := by
    rw [show (3/2 : ℝ) = 1 + 1/2 by norm_num, Real.rpow_add hnorm,
      Real.rpow_one, Real.sqrt_eq_rpow]
  unfold spectralMass
  rw [Real.sqrt_div hnorm.le, norm_inv, Real.inv_rpow hnorm.le, hpower]
  field_simp [hnorm.ne', (Real.sqrt_pos_of_pos hnorm).ne',
    (Real.sqrt_pos_of_pos (by norm_num : (0 : ℝ) < 2)).ne']

private theorem verticalProfile_nonneg (t : ℝ) : 0 ≤ verticalProfile t := by
  unfold verticalProfile
  positivity

private theorem spectralMass_nonneg (ρ : ℂ) : 0 ≤ spectralMass ρ := by
  unfold spectralMass
  positivity

private theorem reciprocal_product_le {r u v : ℝ}
    (hr : 0 < r) (hu : 0 < u) (hv : 0 < v) (hvle : v ≤ u) (htriangle : r ≤ u + v) :
    1 / (r * u * v) ≤ (1 / (r * Real.sqrt (r / 2))) * (1 / (v * Real.sqrt v)) := by
  have hroot₁ := Real.sqrt_le_sqrt (show r / 2 ≤ u by linarith)
  have hroot₂ := Real.sqrt_le_sqrt hvle
  have hdenom : (r * Real.sqrt (r / 2)) * (v * Real.sqrt v) ≤ r * u * v := by
    calc
      _ = r * (Real.sqrt (r / 2) * Real.sqrt v) * v := by ring
      _ ≤ r * (Real.sqrt u * Real.sqrt u) * v := by gcongr
      _ = r * u * v := by rw [Real.mul_self_sqrt hu.le]
  calc
    _ ≤ 1 / ((r * Real.sqrt (r / 2)) * (v * Real.sqrt v)) :=
      one_div_le_one_div_of_le (by positivity) hdenom
    _ = _ := by simp only [one_div, mul_inv_rev]; ring

private theorem denominator_lower {ρ : ℂ} (hρ : ρ.re ≤ 1) (t : ℝ) :
    max 1 |t| ≤ ‖perronLine t + 1‖ ∧
    max 1 |t - ρ.im| ≤ ‖perronLine t - ρ‖ := by
  constructor
  · apply max_le
    · have hre := Complex.re_le_norm (perronLine t + 1)
      simp only [Complex.add_re, perronLine_re, Complex.one_re] at hre
      linarith
    · simpa [perronLine] using Complex.abs_im_le_norm (perronLine t + 1)
  · apply max_le
    · have hre := Complex.re_le_norm (perronLine t - ρ)
      simp only [Complex.sub_re, perronLine_re] at hre
      linarith
    · simpa [perronLine] using Complex.abs_im_le_norm (perronLine t - ρ)

private theorem perron_norm_le_add_one (t : ℝ) : ‖perronLine t‖ ≤ ‖perronLine t + 1‖ := by
  have hsquares : ‖perronLine t‖ ^ 2 ≤ ‖perronLine t + 1‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    norm_num [perronLine, pow_two]
  nlinarith [norm_nonneg (perronLine t), norm_nonneg (perronLine t + 1)]

private theorem reciprocal_le_profile {v t : ℝ} (h : max 1 |t| ≤ v) :
    1 / (v * Real.sqrt v) ≤ verticalProfile t := by
  unfold verticalProfile
  apply one_div_le_one_div_of_le (by positivity)
  exact mul_le_mul h (Real.sqrt_le_sqrt h) (Real.sqrt_nonneg _)
    ((zero_le_one.trans (le_max_left _ _)).trans h)

/-- A summable majorant for each zero's integrated Hadamard term. The two
translated profiles account for the two factors in the vertical denominator. -/
theorem spectralTerm_norm_le {x : ℝ} {ρ : ℂ} (hx : 0 < x) (hρ : ρ.re ≤ 1)
    (hρ0 : ρ ≠ 0) (t : ℝ) :
    ‖spectralTerm x ρ t‖ ≤ x ^ (3 : ℝ) * spectralMass ρ *
      (verticalProfile t + verticalProfile (t - ρ.im)) := by
  have hmass := spectralMass_nonneg ρ
  have hnorm : 0 < ‖ρ‖ := norm_pos_iff.mpr hρ0
  obtain ⟨hupper, hlower⟩ := denominator_lower hρ t
  have hposUpper : 0 < ‖perronLine t + 1‖ := lt_of_lt_of_le (by positivity) hupper
  have hposLower : 0 < ‖perronLine t - ρ‖ := lt_of_lt_of_le (by positivity) hlower
  have htriangle : ‖ρ‖ ≤ ‖perronLine t - ρ‖ + ‖perronLine t + 1‖ := by
    have h := norm_sub_le (perronLine t) (perronLine t - ρ)
    rw [sub_sub_cancel] at h
    exact h.trans (by linarith [perron_norm_le_add_one t])
  have hpower : (perronLine t + 1).re = 3 := by norm_num [Complex.add_re]
  rw [spectralTerm, norm_div, norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx,
    hpower, div_eq_mul_one_div, mul_assoc (x ^ (3 : ℝ)) (spectralMass ρ)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rcases le_total ‖perronLine t + 1‖ ‖perronLine t - ρ‖ with h | h
  · rw [mul_right_comm]
    exact (reciprocal_product_le hnorm hposLower hposUpper h htriangle).trans
      (mul_le_mul_of_nonneg_left ((reciprocal_le_profile hupper).trans
        (le_add_of_nonneg_right (verticalProfile_nonneg _))) hmass)
  · refine (reciprocal_product_le hnorm hposUpper hposLower h ?_).trans ?_
    · simpa only [add_comm] using htriangle
    · exact mul_le_mul_of_nonneg_left ((reciprocal_le_profile hlower).trans
        (le_add_of_nonneg_left (verticalProfile_nonneg _))) hmass

private theorem verticalProfile_integrable : Integrable verticalProfile := by
  have hradial : Integrable (fun t : ℝ => (1 + t^2) ^ (-3/4 : ℝ)) := by
    have h := integrable_rpow_neg_one_add_norm_sq (E := ℝ) (μ := volume) (r := (3/2 : ℝ)) (by norm_num)
    simpa only [Real.norm_eq_abs, sq_abs, show (-(3/2 : ℝ))/2 = -3/4 by norm_num] using h
  have hc : Continuous verticalProfile := by
    have maximum : Continuous (fun t : ℝ => max 1 |t|) := continuous_const.max continuous_abs
    have denominator : Continuous (fun t : ℝ => max 1 |t| * Real.sqrt (max 1 |t|)) :=
      maximum.mul (Real.continuous_sqrt.comp maximum)
    unfold verticalProfile
    refine continuous_const.div denominator fun t => ?_
    have positive : 0 < max 1 |t| := zero_lt_one.trans_le (le_max_left 1 |t|)
    exact mul_ne_zero positive.ne' (Real.sqrt_pos.mpr positive).ne'
  apply (hradial.const_mul (4 : ℝ)).mono' hc.aestronglyMeasurable
  filter_upwards with t
  rw [Real.norm_eq_abs, abs_of_nonneg (verticalProfile_nonneg t)]
  have hm : 0 < max 1 |t| := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hb : 1 + t^2 ≤ 4 * (max 1 |t|)^2 := by
    have ht : |t| ≤ max 1 |t| := le_max_right _ _
    have hOne : 1 ≤ max 1 |t| := le_max_left _ _
    nlinarith [mul_le_mul ht ht (abs_nonneg t) hm.le, sq_abs t, sq_nonneg (max 1 |t| - 1)]
  have hpow : (1 + t^2) ^ (3/4 : ℝ) ≤ 4 * (max 1 |t|) ^ (3/2 : ℝ) := by
    calc
      _ ≤ (4 * (max 1 |t|)^2) ^ (3/4 : ℝ) := Real.rpow_le_rpow (by positivity) hb (by norm_num)
      _ = (4 : ℝ) ^ (3/4 : ℝ) * (max 1 |t|) ^ (3/2 : ℝ) := by
        rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hm.le]
        norm_num
      _ ≤ _ := by
        gcongr
        simpa using (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 4)
          (by norm_num : (3/4 : ℝ) ≤ 1))
  have hmPower : max 1 |t| * Real.sqrt (max 1 |t|) = (max 1 |t|) ^ (3/2 : ℝ) := by
    rw [show (3/2 : ℝ) = 1 + 1/2 by norm_num, Real.rpow_add hm, Real.rpow_one, ← Real.sqrt_eq_rpow]
  unfold verticalProfile
  rw [hmPower, show (-3/4 : ℝ) = -(3/4) by ring,
    Real.rpow_neg (by positivity : 0 ≤ 1 + t^2)]
  rw [← div_eq_mul_inv]
  exact (div_le_div_iff₀ (by positivity) (by positivity)).2 (by simpa using hpow)

theorem spectralTerm_integrable {x : ℝ} {ρ : ℂ} (hx : 0 < x) (hρ : ρ.re ≤ 1)
    (hρ0 : ρ ≠ 0) : Integrable (spectralTerm x ρ) := by
  have hc : Continuous (spectralTerm x ρ) := by
    unfold spectralTerm
    have hbase : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
    have line : Continuous perronLine := by unfold perronLine; fun_prop
    have exponent : Continuous (fun t : ℝ => perronLine t + 1) :=
      line.add continuous_const
    have numerator : Continuous (fun t : ℝ => (x : ℂ) ^ (perronLine t + 1)) :=
      exponent.const_cpow (Or.inl hbase)
    have denominator : Continuous (fun t : ℝ => ρ * (perronLine t + 1) * (perronLine t - ρ)) :=
      (continuous_const.mul exponent).mul (line.sub continuous_const)
    refine numerator.div denominator fun t => ?_
    obtain ⟨hupper, hlower⟩ := denominator_lower hρ t
    exact mul_ne_zero (mul_ne_zero hρ0 (norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hupper)))
      (norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hlower))
  exact ((verticalProfile_integrable.add (verticalProfile_integrable.comp_sub_right ρ.im)).const_mul
    (x ^ (3 : ℝ) * spectralMass ρ)).mono' hc.aestronglyMeasurable
    (Filter.Eventually.of_forall (spectralTerm_norm_le hx hρ hρ0))

theorem spectral_integral_norm_summable {ι : Type*} (zeros : ι → ℂ)
    (hρ : ∀ i, (zeros i).re ≤ 1) (hne : ∀ i, zeros i ≠ 0)
    (hMass : Summable (fun i => spectralMass (zeros i))) {x : ℝ} (hx : 0 < x) :
    Summable (fun i => ∫ t : ℝ, ‖spectralTerm x (zeros i) t‖) := by
  apply ((hMass.mul_left (x ^ (3 : ℝ))).mul_right (2 * ∫ t : ℝ, verticalProfile t)).of_nonneg_of_le
  · intro i
    exact integral_nonneg (fun _ => norm_nonneg _)
  · intro i
    have hshift := verticalProfile_integrable.comp_sub_right (zeros i).im
    calc
      _ ≤ ∫ t : ℝ, (x ^ (3 : ℝ) * spectralMass (zeros i)) *
          (verticalProfile t + verticalProfile (t - (zeros i).im)) :=
        integral_mono (spectralTerm_integrable hx (hρ i) (hne i)).norm
          ((verticalProfile_integrable.add hshift).const_mul _)
          (spectralTerm_norm_le hx (hρ i) (hne i))
      _ = _ := by
        rw [integral_const_mul, integral_add verticalProfile_integrable hshift,
          integral_sub_right_eq_self]
        ring

theorem spectral_hasSum_integrals {ι : Type*} [Countable ι] (zeros : ι → ℂ)
    (hρ : ∀ i, (zeros i).re ≤ 1) (hne : ∀ i, zeros i ≠ 0)
    (hMass : Summable (fun i => spectralMass (zeros i))) {x : ℝ} (hx : 0 < x) :
    HasSum (fun i => ∫ t : ℝ, spectralTerm x (zeros i) t)
      (∫ t : ℝ, ∑' i, spectralTerm x (zeros i) t) :=
  hasSum_integral_of_summable_integral_norm (fun i => spectralTerm_integrable hx (hρ i) (hne i))
    (spectral_integral_norm_summable zeros hρ hne hMass hx)

theorem spectral_series_integrable {ι : Type*} [Countable ι] (zeros : ι → ℂ)
    (hρ : ∀ i, (zeros i).re ≤ 1) (hne : ∀ i, zeros i ≠ 0)
    (hMass : Summable (fun i => spectralMass (zeros i))) {x : ℝ} (hx : 0 < x) :
    Integrable (fun t : ℝ => ∑' i, spectralTerm x (zeros i) t) := by
  have hInt (i : ι) := spectralTerm_integrable hx (hρ i) (hne i)
  let series : ι → Lp ℂ 1 (volume : Measure ℝ) := fun i =>
    Integrable.toL1 (spectralTerm x (zeros i)) (hInt i)
  have hnorm (i : ι) : ‖series i‖ = ∫ t : ℝ, ‖spectralTerm x (zeros i) t‖ := by
    change ‖Integrable.toL1 (spectralTerm x (zeros i)) (hInt i)‖ = _
    rw [Integrable.norm_toL1]
    simp_rw [edist_zero_right]
    change (∫⁻ t : ℝ, ((‖spectralTerm x (zeros i) t‖₊ : ℝ≥0) : ℝ≥0∞)).toReal = _
    have hnonneg : 0 ≤ ∫ t : ℝ, ‖spectralTerm x (zeros i) t‖ :=
      integral_nonneg (fun _ => norm_nonneg _)
    rw [lintegral_coe_eq_integral _ (hInt i).norm]
    change (ENNReal.ofReal (∫ t : ℝ, ‖spectralTerm x (zeros i) t‖)).toReal = _
    exact ENNReal.toReal_ofReal hnonneg
  have hnormSum : Summable (fun i => ‖series i‖) := by
    simp_rw [hnorm]
    exact spectral_integral_norm_summable zeros hρ hne hMass hx
  have hfinite : (∑' i, ‖series i‖ₑ) ≠ ∞ :=
    ENNReal.tsum_coe_ne_top_iff_summable.2 (NNReal.summable_coe.1 hnormSum)
  let _ : Fact (1 ≤ (1 : ℝ≥0∞)) := ⟨le_rfl⟩
  have hAE : ∀ᵐ t : ℝ, ∀ i, series i t = spectralTerm x (zeros i) t :=
    ae_all_iff.2 (fun i => Integrable.coeFn_toL1 (hInt i))
  apply (L1.integrable_coeFn (∑' i, series i)).congr
  filter_upwards [Lp.coeFn_tsum hfinite, hAE] with t ht hteq
  exact ht.trans (tsum_congr hteq)

end ChenSections.IntegratedZetaPerron
