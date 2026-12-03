import ChenSections.MiddleRevisedRadialDensity
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

open MeasureTheory Real Set

namespace ChenSections.MiddleRevised

private theorem logConvolution_primitive {total u : ℝ} (uPos : 0 < u) (remainingPos : 0 < total - u) :
    HasDerivAt (fun x => (log x - log (total - x)) / total) (1 / (u * (total - u))) u := by
  have totalPos : 0 < total := by linarith
  have remaining : HasDerivAt (fun x : ℝ => total - x) (-1) u := (hasDerivAt_id' u).const_sub total
  have derivative := ((Real.hasDerivAt_log uPos.ne').fun_sub
    (remaining.log remainingPos.ne')).div_const total
  have value : (u⁻¹ - (-1 : ℝ) / (total - u)) / total = 1 / (u * (total - u)) := by
    field_simp [uPos.ne', remainingPos.ne', totalPos.ne']
    ring
  simpa only [value] using derivative

/-- Integrating the two reciprocal logarithmic factors at a fixed sum gives
the long-gate density, with zero mass when the gates leave an empty interval. -/
theorem longGateDensity_eq_reciprocal_integral {total leftGate rightGate : ℝ}
    (leftPos : 0 < leftGate) (rightPos : 0 < rightGate) :
    longGateDensity total leftGate rightGate = ∫ u in Ioc leftGate (total - rightGate), 1 / (u * (total - u)) := by
  by_cases supported : leftGate + rightGate < total
  · have ordered : leftGate ≤ total - rightGate := by linarith
    have derivative (u : ℝ) (inside : u ∈ Icc leftGate (total - rightGate)) :
        HasDerivAt (fun x => (log x - log (total - x)) / total) (1 / (u * (total - u))) u :=
      logConvolution_primitive (leftPos.trans_le inside.1) (by linarith [inside.2])
    have integrable : IntervalIntegrable (fun u => 1 / (u * (total - u))) volume leftGate (total - rightGate) := by
      apply ContinuousOn.intervalIntegrable_of_Icc ordered
      intro u hu
      have uPos := leftPos.trans_le hu.1
      have remainingPos : 0 < total - u := by linarith [hu.2]
      apply ContinuousAt.continuousWithinAt
      fun_prop (disch := positivity)
    rw [← intervalIntegral.integral_of_le ordered,
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ordered
        (fun u hu => (derivative u hu).continuousAt.continuousWithinAt)
        (fun u hu => derivative u ⟨hu.1.le, hu.2.le⟩) integrable,
      longGateDensity, ite_eq_left supported]
    have leftRemaining : 0 < total - leftGate := by linarith
    have rightRemaining : 0 < total - rightGate := by linarith
    rw [Real.log_div (mul_ne_zero leftRemaining.ne' rightRemaining.ne') (mul_ne_zero leftPos.ne' rightPos.ne'),
      Real.log_mul leftRemaining.ne' rightRemaining.ne', Real.log_mul leftPos.ne' rightPos.ne',
      show total - (total - rightGate) = rightGate by ring]
    ring
  · have empty : Ioc leftGate (total - rightGate) = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro u inside
      exact supported (by linarith [inside.1, inside.2])
    simp [longGateDensity, supported, empty]

#print axioms longGateDensity_eq_reciprocal_integral

end ChenSections.MiddleRevised
