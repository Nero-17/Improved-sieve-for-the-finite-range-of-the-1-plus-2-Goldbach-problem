import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

namespace ChenSections.MiddleRevised

noncomputable section

open MeasureTheory

def reciprocalKernel (x : ℝ) : ℝ := 1 / (x * Real.log x)

def reciprocalKernelDerivative (x : ℝ) : ℝ := -(1 + 1 / Real.log x) / (x ^ 2 * Real.log x)

theorem reciprocalKernel_hasDerivAt (x : ℝ) (oneLt : 1 < x) :
    HasDerivAt reciprocalKernel (reciprocalKernelDerivative x) x := by
  have xNe : x ≠ 0 := by linarith
  have logNe := (Real.log_pos oneLt).ne'
  have derivative := (hasDerivAt_const x (1 : ℝ)).div
    ((hasDerivAt_id x).mul (Real.hasDerivAt_log xNe)) (mul_ne_zero xNe logNe)
  convert derivative using 1
  · rfl
  · simp [reciprocalKernelDerivative, div_eq_mul_inv]
    try field_simp [xNe, logNe]

theorem reciprocalKernelDerivative_continuousOn {left right : ℝ} (oneLt : 1 < left) :
    ContinuousOn reciprocalKernelDerivative (Set.Icc left right) := by
  intro x hx
  have xPos : 0 < x := by linarith [hx.1]
  have logPos := Real.log_pos (oneLt.trans_le hx.1)
  apply ContinuousAt.continuousWithinAt
  unfold reciprocalKernelDerivative
  fun_prop (disch := positivity)

/-- The continuous baseline for prime reciprocal mass after integration by
parts against the Chebyshev function. -/
theorem reciprocalKernel_baseline {left right : ℝ} (oneLt : 1 < left) (ordered : left ≤ right) :
    (∫ x in left..right, reciprocalKernelDerivative x * x) =
      (reciprocalKernel right * right - Real.log (Real.log right)) -
        (reciprocalKernel left * left - Real.log (Real.log left)) := by
  have derivative (x : ℝ) (hx : x ∈ Set.Icc left right) :
      HasDerivAt (fun w => reciprocalKernel w * w - Real.log (Real.log w))
        (reciprocalKernelDerivative x * x) x := by
    have xNe : x ≠ 0 := by linarith [hx.1]
    have logNe := (Real.log_pos (oneLt.trans_le hx.1)).ne'
    have logLog := (Real.hasDerivAt_log logNe).comp x (Real.hasDerivAt_log xNe)
    have together := ((reciprocalKernel_hasDerivAt x (oneLt.trans_le hx.1)).mul (hasDerivAt_id x)).sub logLog
    change HasDerivAt (fun w => reciprocalKernel w * w - Real.log (Real.log w))
      (reciprocalKernelDerivative x * x + reciprocalKernel x * 1 - (Real.log x)⁻¹ * x⁻¹) x at together
    have derivativeValue : reciprocalKernelDerivative x * x + reciprocalKernel x * 1 -
        (Real.log x)⁻¹ * x⁻¹ = reciprocalKernelDerivative x * x := by
      simp [reciprocalKernel, one_div, mul_inv_rev]
    rwa [derivativeValue] at together
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ordered
  · intro x hx
    exact (derivative x hx).continuousAt.continuousWithinAt
  · intro x hx
    exact derivative x ⟨hx.1.le, hx.2.le⟩
  · exact (reciprocalKernelDerivative_continuousOn oneLt |>.mul continuousOn_id).intervalIntegrable_of_Icc ordered

#print axioms reciprocalKernel_baseline

end

end ChenSections.MiddleRevised
