import ChenSections.MiddleRevisedReciprocalTail

namespace UnifiedSievePilot

open ChenSections.MiddleRevised Filter MeasureTheory Real Set

noncomputable section

private theorem centralReciprocalKernel_timesEnvelope {x : ℝ} (large : 1 < x) :
    reciprocalKernel x * (sqrt x * log x ^ 2 / (8 * π)) = log x / (8 * π * sqrt x) := by
  have positive := zero_lt_one.trans large
  have rootPositive := sqrt_pos.mpr positive
  unfold reciprocalKernel
  field_simp [positive.ne', (log_pos large).ne', Real.pi_ne_zero, rootPositive.ne']
  nlinarith only [sq_sqrt positive.le]

private theorem centralReciprocalKernelDerivative_timesEnvelope {x : ℝ} (large : 1 < x) :
    -reciprocalKernelDerivative x * (sqrt x * log x ^ 2 / (8 * π)) =
      (log x + 1) / (8 * π * x * sqrt x) := by
  have positive := zero_lt_one.trans large
  have logNe := (log_pos large).ne'
  unfold reciprocalKernelDerivative
  rw [neg_div, neg_neg]
  calc
    _ = (log x + 1) * sqrt x / (8 * π * x ^ 2) := by
      field_simp [positive.ne', logNe, pi_pos.ne']
    _ = _ := by
      apply (div_eq_div_iff (by positivity : 8 * π * x ^ 2 ≠ 0)
        (by positivity : 8 * π * x * sqrt x ≠ 0)).2
      calc
        _ = (log x + 1) * (8 * π * x) * (sqrt x * sqrt x) := by ring
        _ = _ := by rw [mul_self_sqrt positive.le]; ring

private def centralSchoenfeldPrimitive (x : ℝ) : ℝ := -((2 * log x + 6) / sqrt x) / (8 * π)

private theorem centralSchoenfeldPrimitive_hasDerivAt {x : ℝ} (positive : 0 < x) :
    HasDerivAt centralSchoenfeldPrimitive ((log x + 1) / (8 * π * x * sqrt x)) x := by
  have rootNe := (sqrt_pos.2 positive).ne'
  have numerator := ((Real.hasDerivAt_log positive.ne').const_mul 2).add_const 6
  have derivative := (numerator.div (Real.hasDerivAt_sqrt positive.ne') rootNe).neg.div_const (8 * π)
  change HasDerivAt centralSchoenfeldPrimitive
    (-((2 * x⁻¹ * sqrt x - (2 * log x + 6) * (1 / (2 * sqrt x))) / (sqrt x)^2) / (8 * π)) x
      at derivative
  have first : 2 * x⁻¹ * sqrt x = 2 / sqrt x := by
    apply (eq_div_iff rootNe).2
    calc
      _ = (2 * x⁻¹) * (sqrt x * sqrt x) := by ring
      _ = _ := by rw [mul_self_sqrt positive.le, mul_assoc, inv_mul_cancel₀ positive.ne', mul_one]
  have second : (2 * log x + 6) * (1 / (2 * sqrt x)) = (log x + 3) / sqrt x := by
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  have value : -((2 * x⁻¹ * sqrt x - (2 * log x + 6) * (1 / (2 * sqrt x))) /
        (sqrt x)^2) / (8 * π) = (log x + 1) / (8 * π * x * sqrt x) := by
    rw [first, second, sq_sqrt positive.le]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  rwa [value] at derivative

/-- Lower side of Schoenfeld's signed finite reciprocal-prime discrepancy. -/
theorem centralReciprocalPrimeMass_ge_of_schoenfeld {left right : ℝ}
    (leftLarge : 1 < left) (ordered : left ≤ right)
    (theta : ∀ x ∈ Icc left right, |Chebyshev.theta x - x| ≤ sqrt x * log x ^ 2 / (8 * π)) :
    log (log right) - log (log left) - (3 * log left + 6) / (8 * π * sqrt left) ≤
      reciprocalPrimeMass left right := by
  let density (x : ℝ) := (log x + 1) / (8 * π * x * sqrt x)
  have positive {x : ℝ} (member : x ∈ Icc left right) : 0 < x :=
    zero_lt_one.trans (leftLarge.trans_le member.1)
  have densityContinuous : ContinuousOn density (Icc left right) := by
    intro x member
    have := positive member
    apply ContinuousAt.continuousWithinAt
    unfold density
    fun_prop (disch := positivity)
  have densityIntegrable := densityContinuous.intervalIntegrable_of_Icc ordered (μ := volume)
  have densityIntegral : (∫ x in left..right, density x) =
      centralSchoenfeldPrimitive right - centralSchoenfeldPrimitive left := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ordered
    · intro x member
      exact (centralSchoenfeldPrimitive_hasDerivAt (positive member)).continuousAt.continuousWithinAt
    · intro x member
      exact centralSchoenfeldPrimitive_hasDerivAt (positive ⟨member.1.le, member.2.le⟩)
    · exact densityIntegrable
  have kernelContinuous : ContinuousOn (fun x => -reciprocalKernelDerivative x) (uIcc left right) := by
    rw [uIcc_of_le ordered]
    exact (reciprocalKernelDerivative_continuousOn leftLarge).neg
  have thetaIntegrable := Chebyshev.theta_mono.intervalIntegrable (μ := volume) (a := left) (b := right)
  have selfIntegrable := continuous_id.intervalIntegrable (μ := volume) left right
  have differenceIntegrable := (thetaIntegrable.sub selfIntegrable).continuousOn_mul kernelContinuous
  have compare := intervalIntegral.integral_mono_on ordered densityIntegrable.neg differenceIntegrable
    (fun x member => show -density x ≤ -reciprocalKernelDerivative x * (Chebyshev.theta x - x) by
      have large := leftLarge.trans_le member.1
      have derivativeNonneg : 0 ≤ -reciprocalKernelDerivative x := by
        unfold reciprocalKernelDerivative
        rw [neg_div, neg_neg]
        positivity [log_pos large]
      have estimate := mul_le_mul_of_nonneg_left (abs_le.mp (theta x member)).1 derivativeNonneg
      rw [mul_neg, centralReciprocalKernelDerivative_timesEnvelope large] at estimate
      exact estimate)
  change (∫ x in left..right, -density x) ≤
    ∫ x in left..right, -reciprocalKernelDerivative x * (Chebyshev.theta x - x) at compare
  rw [intervalIntegral.integral_neg, densityIntegral] at compare
  have boundary {x : ℝ} (member : x ∈ Icc left right) :
      |reciprocalKernel x * (Chebyshev.theta x - x)| ≤ log x / (8 * π * sqrt x) := by
    have large := leftLarge.trans_le member.1
    have kernelNonneg : 0 ≤ reciprocalKernel x := by unfold reciprocalKernel; positivity [log_pos large]
    rw [abs_mul, abs_of_nonneg kernelNonneg]
    exact (mul_le_mul_of_nonneg_left (theta x member) kernelNonneg).trans_eq
      (centralReciprocalKernel_timesEnvelope large)
  have leftBoundary := (abs_le.mp (boundary (x := left) ⟨le_rfl, ordered⟩)).2
  have rightBoundary := (abs_le.mp (boundary (x := right) ⟨ordered, le_rfl⟩)).1
  have rightNonneg : 0 ≤ (log right + 6) / (8 * π * sqrt right) := by
    positivity [log_pos (leftLarge.trans_le ordered)]
  have charge :
      -(log right / (8 * π * sqrt right)) - log left / (8 * π * sqrt left) -
        (centralSchoenfeldPrimitive right - centralSchoenfeldPrimitive left) =
      -((3 * log left + 6) / (8 * π * sqrt left)) + (log right + 6) / (8 * π * sqrt right) := by
    unfold centralSchoenfeldPrimitive
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  linarith only [reciprocalPrimeMass_signed_defect leftLarge ordered, compare,
    leftBoundary, rightBoundary, rightNonneg, charge]

/-- Explicit finite two-sided signed reciprocal discrepancy, with no
Mertens constant assumption. -/
theorem centralReciprocalPrimeMass_abs_of_schoenfeld {left right : ℝ}
    (leftLarge : 1 < left) (ordered : left ≤ right)
    (theta : ∀ x ∈ Icc left right, |Chebyshev.theta x - x| ≤ sqrt x * log x ^ 2 / (8 * π)) :
    |reciprocalPrimeMass left right - (log (log right) - log (log left))| ≤
      (3 * log left + 6) / (8 * π * sqrt left) := by
  exact abs_le.mpr ⟨by linarith only [centralReciprocalPrimeMass_ge_of_schoenfeld leftLarge ordered theta],
    by linarith only [reciprocalPrimeMass_le_of_schoenfeld leftLarge ordered theta]⟩

#print axioms centralReciprocalPrimeMass_ge_of_schoenfeld
#print axioms centralReciprocalPrimeMass_abs_of_schoenfeld

end
end UnifiedSievePilot
