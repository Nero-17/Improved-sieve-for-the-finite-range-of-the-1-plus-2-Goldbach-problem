import OrdinaryDirectedLog
import PilotFinitePsiBillion
import ChenSections.MiddleRevisedPrimeReciprocal

namespace UnifiedSievePilot

open Real Set MeasureTheory ChenSections.MiddleRevised

noncomputable section

private theorem centralVolume_log_anchor : (9.7 : ℝ) ≤ log 16384 := by
  have sound := ordinaryRationalLog_sound (input := 16384) (scale := 14) (by decide) 12
  calc
    _ = (97 / 10 : ℝ) := by norm_num
    _ ≤ ((ordinaryRationalLog 16384 14 12).1 : ℝ) := by
      have rationalBound : (97 / 10 : ℚ) ≤ (ordinaryRationalLog 16384 14 12).1 := by
        decide +kernel
      simpa only [Rat.cast_div, Rat.cast_ofNat] using
        (Rat.cast_le.mpr rationalBound :
          ((97 / 10 : ℚ) : ℝ) ≤ ((ordinaryRationalLog 16384 14 12).1 : ℝ))
    _ ≤ _ := by simpa using sound.1

private theorem centralVolume_sqrt_anchor : sqrt (16384 : ℝ) = 128 := by
  rw [show (16384 : ℝ) = (128 : ℝ)^2 by norm_num, sqrt_sq (by norm_num)]

private theorem centralVolume_sqrt_div {x : ℝ} (positive : 0 < x) :
    sqrt x / x = 1 / sqrt x := by
  apply (div_eq_div_iff positive.ne' (sqrt_pos.mpr positive).ne').mpr
  rw [mul_self_sqrt positive.le, one_mul]

private theorem centralVolume_finite_defect {x : ℝ} (lower : 16384 ≤ x)
    (upper : x ≤ 10^9) : Chebyshev.theta x - x ≤ (0.8 : ℝ) * sqrt x := by
  have psi := (abs_le.mp (PsiFinite.psi_abs_sub_le_four_fifths_sqrt_to_one_billion
    ((by norm_num : (1500 : ℝ) ≤ 16384).trans lower) upper)).2
  linarith only [psi, Chebyshev.theta_le_psi x]

private theorem centralVolume_density_bound {x : ℝ} (lower : 16384 ≤ x)
    (upper : x ≤ 10^9) :
    -reciprocalKernelDerivative x * (Chebyshev.theta x - x) ≤ (0.0912 : ℝ) / (x * sqrt x) := by
  have positive : 0 < x := (by norm_num : (0 : ℝ) < 16384).trans_le lower
  have logLower := centralVolume_log_anchor.trans (log_le_log (by norm_num) lower)
  have logPositive : 0 < log x := (by norm_num : (0 : ℝ) < 9.7).trans_le logLower
  have invLog := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1)
    (by norm_num : (0 : ℝ) < 9.7) logLower
  have logarithmic : (1 + 1 / log x) / log x ≤ (0.114 : ℝ) := by
    calc
      _ ≤ (1 + 1 / (9.7 : ℝ)) / log x :=
        div_le_div_of_nonneg_right (add_le_add le_rfl invLog) logPositive.le
      _ ≤ (1 + 1 / (9.7 : ℝ)) / 9.7 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) logLower
      _ ≤ _ := by norm_num
  have derivativeNonneg : 0 ≤ -reciprocalKernelDerivative x := by
    unfold reciprocalKernelDerivative
    rw [neg_div, neg_neg]
    positivity
  calc
    _ ≤ -reciprocalKernelDerivative x * ((0.8 : ℝ) * sqrt x) :=
      mul_le_mul_of_nonneg_left (centralVolume_finite_defect lower upper) derivativeNonneg
    _ = (0.8 * ((1 + 1 / log x) / log x) / x) * (sqrt x / x) := by
      unfold reciprocalKernelDerivative
      field_simp [positive.ne', logPositive.ne']
    _ = (0.8 * ((1 + 1 / log x) / log x)) / (x * sqrt x) := by
      rw [centralVolume_sqrt_div positive]
      ring
    _ ≤ _ := div_le_div_of_nonneg_right
      ((mul_le_mul_of_nonneg_left logarithmic (by norm_num)).trans_eq (by norm_num))
      (mul_nonneg positive.le (sqrt_nonneg _))

private theorem centralVolume_density_primitive {x : ℝ} (positive : 0 < x) :
    HasDerivAt (fun t : ℝ => -(0.1824 : ℝ) / sqrt t) ((0.0912 : ℝ) / (x * sqrt x)) x := by
  have rootNe := (sqrt_pos.mpr positive).ne'
  have derivative := (hasDerivAt_const x (-(0.1824 : ℝ))).div
    (Real.hasDerivAt_sqrt positive.ne') rootNe
  convert derivative using 1
  simp only [zero_mul, zero_sub, sq_sqrt positive.le]
  field_simp [positive.ne', rootNe]
  ring

/-- Finite signed partial summation from the actual anchor to the end of the
verified finite ψ range. Only the actual θ value at the anchor is an input. -/
theorem centralVolume_finite_reciprocal {right : ℝ} (lower : 16384 ≤ right)
    (upper : right ≤ 10^9) (thetaAnchor : 16254 ≤ Chebyshev.theta 16384) :
    reciprocalPrimeMass 16384 right ≤ log (log right) - log (log 16384) + 0.00289 := by
  have oneLt : (1 : ℝ) < 16384 := by norm_num
  let density (x : ℝ) : ℝ := (0.0912 : ℝ) / (x * sqrt x)
  have densityContinuous : ContinuousOn density (Icc 16384 right) := by
    intro x member
    have positive : 0 < x := (by norm_num : (0 : ℝ) < 16384).trans_le member.1
    apply ContinuousAt.continuousWithinAt
    unfold density
    fun_prop (disch := positivity)
  have densityIntegrable := densityContinuous.intervalIntegrable_of_Icc lower (μ := volume)
  have integral : (∫ x in (16384 : ℝ)..right, density x) =
      -(0.1824 : ℝ) / sqrt right - (-(0.1824 : ℝ) / sqrt 16384) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le lower
    · intro x member
      exact (centralVolume_density_primitive
        ((by norm_num : (0 : ℝ) < 16384).trans_le member.1)).continuousAt.continuousWithinAt
    · intro x member
      exact centralVolume_density_primitive ((by norm_num : (0 : ℝ) < 16384).trans member.1)
    · exact densityIntegrable
  have kernelContinuous : ContinuousOn (fun x => -reciprocalKernelDerivative x) (uIcc 16384 right) := by
    rw [uIcc_of_le lower]
    exact (reciprocalKernelDerivative_continuousOn oneLt).neg
  have thetaIntegrable := Chebyshev.theta_mono.intervalIntegrable (μ := volume)
    (a := (16384 : ℝ)) (b := right)
  have selfIntegrable := continuous_id.intervalIntegrable (μ := volume) 16384 right
  have defectIntegrable := (thetaIntegrable.sub selfIntegrable).continuousOn_mul kernelContinuous
  have intake := intervalIntegral.integral_mono_on lower defectIntegrable densityIntegrable
    (fun x member => centralVolume_density_bound member.1 (member.2.trans upper))
  change (∫ x in (16384 : ℝ)..right, -reciprocalKernelDerivative x * (Chebyshev.theta x - x)) ≤
    ∫ x in (16384 : ℝ)..right, density x at intake
  rw [integral, centralVolume_sqrt_anchor] at intake
  have nonpos : -(0.1824 : ℝ) / sqrt right ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) (sqrt_nonneg _)
  have leftBoundary : -(reciprocalKernel 16384 * (Chebyshev.theta 16384 - 16384)) ≤ 0.00082 := by
    unfold reciprocalKernel
    have rearrange :
        -((1 / ((16384 : ℝ) * log 16384)) * (Chebyshev.theta 16384 - 16384)) =
          (16384 - Chebyshev.theta 16384) / (16384 * log 16384) := by ring
    rw [rearrange]
    exact (div_le_iff₀ (mul_pos (by norm_num) (log_pos oneLt))).2
      (by linarith only [thetaAnchor, centralVolume_log_anchor])
  have rightPositive := zero_lt_one.trans (oneLt.trans_le lower)
  have logRight := centralVolume_log_anchor.trans (log_le_log (by norm_num) lower)
  have sqrtRight := (le_of_eq centralVolume_sqrt_anchor.symm).trans (sqrt_le_sqrt lower)
  have kernelNonneg : 0 ≤ reciprocalKernel right := by
    unfold reciprocalKernel
    have := log_pos (oneLt.trans_le lower)
    positivity
  have rightBoundary : reciprocalKernel right * (Chebyshev.theta right - right) ≤ 0.000645 := by
    calc
      _ ≤ reciprocalKernel right * (0.8 * sqrt right) :=
        mul_le_mul_of_nonneg_left (centralVolume_finite_defect lower upper) kernelNonneg
      _ = (0.8 / log right) * (sqrt right / right) := by unfold reciprocalKernel; ring
      _ = 0.8 / (sqrt right * log right) := by rw [centralVolume_sqrt_div rightPositive]; ring
      _ ≤ _ := (div_le_iff₀ (mul_pos (sqrt_pos.mpr rightPositive) (log_pos (oneLt.trans_le lower)))).2 (by
        have h := mul_le_mul sqrtRight logRight (by norm_num) (sqrt_nonneg right)
        linarith only [h])
  linarith only [reciprocalPrimeMass_signed_defect oneLt lower, leftBoundary, rightBoundary, intake, nonpos]

#print axioms centralVolume_finite_reciprocal

end

end UnifiedSievePilot
