import ChenSections.MiddleRevisedPrimeReciprocal
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

open MeasureTheory Real

namespace ChenSections.MiddleRevised

noncomputable section

private theorem reciprocalKernel_nonneg {x : ℝ} (oneLt : 1 < x) : 0 ≤ reciprocalKernel x := by
  unfold reciprocalKernel
  have logPos := log_pos oneLt
  positivity

private theorem neg_reciprocalKernelDerivative_nonneg {x : ℝ} (oneLt : 1 < x) :
    0 ≤ -reciprocalKernelDerivative x := by
  unfold reciprocalKernelDerivative
  rw [neg_div, neg_neg]
  have logPos := log_pos oneLt
  positivity

private theorem reciprocalDefect_integrable {left right : ℝ} (oneLt : 1 < left) (ordered : left ≤ right) :
    IntervalIntegrable (fun t => -reciprocalKernelDerivative t * (Chebyshev.theta t - t)) volume left right := by
  have thetaIntegrable := Chebyshev.theta_mono.intervalIntegrable (μ := volume) (a := left) (b := right)
  have selfIntegrable := continuous_id.intervalIntegrable (μ := volume) left right
  have kernelContinuous : ContinuousOn (fun t => -reciprocalKernelDerivative t) (Set.uIcc left right) := by
    rw [Set.uIcc_of_le ordered]
    exact (reciprocalKernelDerivative_continuousOn oneLt).neg
  exact (thetaIntegrable.sub selfIntegrable).continuousOn_mul kernelContinuous

private theorem reciprocalDefect_integral_nonpos {left right : ℝ} (oneLt : 1 < left) (ordered : left ≤ right)
    (thetaUpper : ∀ x ∈ Set.Icc left right, Chebyshev.theta x ≤ x) :
    (∫ x in left..right, -reciprocalKernelDerivative x * (Chebyshev.theta x - x)) ≤ 0 := by
  have compared := intervalIntegral.integral_mono_on ordered (reciprocalDefect_integrable oneLt ordered)
    (intervalIntegrable_const (c := (0 : ℝ))) (fun x hx =>
      mul_nonpos_of_nonneg_of_nonpos (neg_reciprocalKernelDerivative_nonneg (oneLt.trans_le hx.1))
        (sub_nonpos.mpr (thetaUpper x hx)))
  simpa using compared

/-- While the signed Chebyshev error is nonpositive, only the lower
endpoint can contribute a positive excess in the reciprocal sum. -/
theorem reciprocalPrimeMass_le_of_theta_le_self {left right leftFee : ℝ}
    (oneLt : 1 < left) (ordered : left ≤ right)
    (thetaUpper : ∀ x ∈ Set.Icc left right, Chebyshev.theta x ≤ x)
    (leftBound : -reciprocalKernel left * (Chebyshev.theta left - left) ≤ leftFee) :
    reciprocalPrimeMass left right ≤ Real.log (Real.log right) - Real.log (Real.log left) + leftFee := by
  have integralNonpos := reciprocalDefect_integral_nonpos oneLt ordered thetaUpper
  have rightBoundary : reciprocalKernel right * (Chebyshev.theta right - right) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (reciprocalKernel_nonneg (oneLt.trans_le ordered))
      (sub_nonpos.mpr (thetaUpper right ⟨ordered, le_rfl⟩))
  have signed := reciprocalPrimeMass_signed_defect oneLt ordered
  linarith only [signed, rightBoundary, integralNonpos, show
    -(reciprocalKernel left * (Chebyshev.theta left - left)) ≤ leftFee by simpa only [neg_mul] using leftBound]

/-- The one-sided Schoenfeld density after multiplication by the negative
derivative of the reciprocal-prime kernel. -/
theorem reciprocalDefect_le_schoenfeld {x : ℝ} (oneLt : 1 < x)
    (thetaUpper : Chebyshev.theta x - x ≤ sqrt x * log x ^ 2 / (8 * π)) :
    -reciprocalKernelDerivative x * (Chebyshev.theta x - x) ≤
      (log x + 1) / (8 * π * x * sqrt x) := by
  have positive : 0 < x := by linarith
  have logNe := (log_pos oneLt).ne'
  refine (mul_le_mul_of_nonneg_left thetaUpper (neg_reciprocalKernelDerivative_nonneg oneLt)).trans_eq ?_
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

private def schoenfeldPrimitive (x : ℝ) : ℝ := -((2 * log x + 6) / sqrt x) / (8 * π)

private theorem schoenfeldPrimitive_hasDerivAt {x : ℝ} (positive : 0 < x) :
    HasDerivAt schoenfeldPrimitive ((log x + 1) / (8 * π * x * sqrt x)) x := by
  have rootNe := (sqrt_pos.2 positive).ne'
  have numerator := ((Real.hasDerivAt_log positive.ne').const_mul 2).add_const 6
  have derivative := (numerator.div (Real.hasDerivAt_sqrt positive.ne') rootNe).neg.div_const (8 * π)
  change HasDerivAt schoenfeldPrimitive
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

/-- Integrated Schoenfeld upper bound for the signed reciprocal-prime
defect on an interval above the crossing. -/
theorem reciprocalDefect_integral_le_schoenfeld {left right : ℝ} (oneLt : 1 < left)
    (ordered : left ≤ right) (thetaUpper : ∀ t ∈ Set.Icc left right,
      Chebyshev.theta t - t ≤ sqrt t * log t ^ 2 / (8 * π)) :
    (∫ t in left..right, -reciprocalKernelDerivative t * (Chebyshev.theta t - t)) ≤
      ((2 * log left + 6) / sqrt left - (2 * log right + 6) / sqrt right) / (8 * π) := by
  have continuous : ContinuousOn (fun t => (log t + 1) / (8 * π * t * sqrt t))
      (Set.Icc left right) := by
    intro t ht
    have positive : 0 < t := by linarith [ht.1]
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch := positivity)
  have integrable := continuous.intervalIntegrable_of_Icc ordered (μ := volume)
  have integral : (∫ t in left..right, (log t + 1) / (8 * π * t * sqrt t)) =
      schoenfeldPrimitive right - schoenfeldPrimitive left := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ordered
    · intro t ht
      exact (schoenfeldPrimitive_hasDerivAt (by linarith [ht.1] : 0 < t)).continuousAt.continuousWithinAt
    · intro t ht
      exact schoenfeldPrimitive_hasDerivAt (by linarith [ht.1])
    · exact integrable
  calc
    _ ≤ ∫ t in left..right, (log t + 1) / (8 * π * t * sqrt t) :=
      intervalIntegral.integral_mono_on ordered (reciprocalDefect_integrable oneLt ordered) integrable
        (fun t ht => reciprocalDefect_le_schoenfeld (oneLt.trans_le ht.1) (thetaUpper t ht))
    _ = _ := by rw [integral]; unfold schoenfeldPrimitive; ring

private theorem reciprocalBoundary_abs_le_schoenfeld {x : ℝ} (oneLt : 1 < x)
    (thetaAbs : |Chebyshev.theta x - x| ≤ sqrt x * log x ^ 2 / (8 * π)) :
    |reciprocalKernel x * (Chebyshev.theta x - x)| ≤ log x / (8 * π * sqrt x) := by
  have positive : 0 < x := by linarith
  have logNe := (log_pos oneLt).ne'
  have kernel := reciprocalKernel_nonneg oneLt
  rw [abs_mul, abs_of_nonneg kernel]
  refine (mul_le_mul_of_nonneg_left thetaAbs kernel).trans_eq ?_
  unfold reciprocalKernel
  calc
    _ = log x * sqrt x / (8 * π * x) := by
      field_simp [positive.ne', logNe, pi_pos.ne']
    _ = _ := by
      apply (div_eq_div_iff (by positivity : 8 * π * x ≠ 0)
        (by positivity : 8 * π * sqrt x ≠ 0)).2
      calc
        _ = log x * (8 * π) * (sqrt x * sqrt x) := by ring
        _ = _ := by rw [mul_self_sqrt positive.le]; ring

private theorem schoenfeld_right_charge {threshold right : ℝ} (oneLt : 1 < right) :
    log right / (8 * π * sqrt right) +
      ((2 * log threshold + 6) / sqrt threshold - (2 * log right + 6) / sqrt right) / (8 * π) ≤
    (2 * log threshold + 6) / (8 * π * sqrt threshold) := by
  calc
    _ = (2 * log threshold + 6) / (8 * π * sqrt threshold) -
        (log right + 6) / (8 * π * sqrt right) := by
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    _ ≤ _ := sub_le_self _ (by have := log_pos oneLt; positivity)

/-- A crossing interval has a finite left charge and a Schoenfeld tail
charge at the crossing, with no contribution from an artificial endpoint. -/
theorem reciprocalPrimeMass_le_of_theta_crossing {left threshold right leftFee : ℝ}
    (oneLt : 1 < left) (leftOrder : left ≤ threshold) (rightOrder : threshold ≤ right)
    (thetaLow : ∀ x ∈ Set.Icc left threshold, Chebyshev.theta x ≤ x)
    (thetaHigh : ∀ x ∈ Set.Icc threshold right,
      |Chebyshev.theta x - x| ≤ sqrt x * log x ^ 2 / (8 * π))
    (leftBound : -reciprocalKernel left * (Chebyshev.theta left - left) ≤ leftFee) :
    reciprocalPrimeMass left right ≤ Real.log (Real.log right) - Real.log (Real.log left) +
      (leftFee + (2 * log threshold + 6) / (8 * π * sqrt threshold)) := by
  have thresholdGt := oneLt.trans_le leftOrder
  have rightGt := thresholdGt.trans_le rightOrder
  have lowIntegrable := reciprocalDefect_integrable oneLt leftOrder
  have highIntegrable := reciprocalDefect_integrable thresholdGt rightOrder
  have lowIntegral := reciprocalDefect_integral_nonpos oneLt leftOrder thetaLow
  have highIntegral := reciprocalDefect_integral_le_schoenfeld thresholdGt rightOrder
    (fun x hx => (abs_le.mp (thetaHigh x hx)).2)
  have rightBoundary := (abs_le.mp (reciprocalBoundary_abs_le_schoenfeld rightGt
    (thetaHigh right ⟨rightOrder, le_rfl⟩))).2
  have split := intervalIntegral.integral_add_adjacent_intervals lowIntegrable highIntegrable
  have signed := reciprocalPrimeMass_signed_defect oneLt (leftOrder.trans rightOrder)
  have fee : -(reciprocalKernel left * (Chebyshev.theta left - left)) ≤ leftFee := by
    simpa only [neg_mul] using leftBound
  linarith only [signed, split, lowIntegral, highIntegral, rightBoundary, fee, schoenfeld_right_charge (threshold := threshold) rightGt]

/-- An interval wholly above the crossing uses the Schoenfeld estimate at
both endpoints and on the interval. -/
theorem reciprocalPrimeMass_le_of_schoenfeld {left right : ℝ}
    (oneLt : 1 < left) (ordered : left ≤ right)
    (thetaAbs : ∀ x ∈ Set.Icc left right,
      |Chebyshev.theta x - x| ≤ sqrt x * log x ^ 2 / (8 * π)) :
    reciprocalPrimeMass left right ≤ Real.log (Real.log right) - Real.log (Real.log left) +
      (3 * log left + 6) / (8 * π * sqrt left) := by
  have rightGt := oneLt.trans_le ordered
  have integralBound := reciprocalDefect_integral_le_schoenfeld oneLt ordered
    (fun x hx => (abs_le.mp (thetaAbs x hx)).2)
  have rightBoundary := (abs_le.mp (reciprocalBoundary_abs_le_schoenfeld rightGt
    (thetaAbs right ⟨ordered, le_rfl⟩))).2
  have leftBoundary := (abs_le.mp (reciprocalBoundary_abs_le_schoenfeld oneLt
    (thetaAbs left ⟨le_rfl, ordered⟩))).1
  have signed := reciprocalPrimeMass_signed_defect oneLt ordered
  have combine : log left / (8 * π * sqrt left) + (2 * log left + 6) / (8 * π * sqrt left) =
      (3 * log left + 6) / (8 * π * sqrt left) := by ring
  linarith only [signed, integralBound, rightBoundary, leftBoundary,
    schoenfeld_right_charge (threshold := left) rightGt, combine]

#print axioms reciprocalPrimeMass_le_of_theta_le_self
#print axioms reciprocalDefect_le_schoenfeld
#print axioms reciprocalDefect_integral_le_schoenfeld
#print axioms reciprocalPrimeMass_le_of_theta_crossing
#print axioms reciprocalPrimeMass_le_of_schoenfeld

end

end ChenSections.MiddleRevised
