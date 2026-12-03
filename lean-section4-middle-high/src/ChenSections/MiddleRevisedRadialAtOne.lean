import ChenSections.MiddleRevisedRadialDerivative
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

open MeasureTheory Real Set

namespace ChenSections.MiddleRevised

private theorem radialSubstitution_hasDerivAt {gate u : ℝ} (below : u < 1) :
    HasDerivAt (fun x => 1 - 2 * gate / (1 - x)) (-(2 * gate) / (1 - u)^2) u := by
  have positive : 0 < 1 - u := sub_pos.mpr below
  have shift : HasDerivAt (fun x : ℝ => 1 - x) (-1) u := (hasDerivAt_id' u).const_sub 1
  have quotient := (hasDerivAt_const u (2 * gate)).div shift positive.ne'
  have derivative := (hasDerivAt_const u (1 : ℝ)).fun_sub quotient
  have value : 0 - (0 * (1 - u) - (2 * gate) * (-1)) / (1 - u)^2 = -(2 * gate) / (1 - u)^2 := by ring
  simpa only [value, Pi.div_apply] using derivative

/-- Substitution turning the radial convolution at total one into the logarithmic series integral. -/
theorem radialB_at_one_eq_logRatio {shortGate longGate : ℝ}
    (shortPos : 0 < shortGate) (longPos : 0 < longGate) (supported : shortGate + 2 * longGate < 1) :
    radialB 1 shortGate longGate =
      ∫ w in 0..((1 - 2 * longGate - shortGate) / (1 - shortGate)),
        log ((1 + w) / (1 - w)) / (2 * (1 - 2 * longGate - w)) := by
  let substitution (u : ℝ) := 1 - 2 * longGate / (1 - u)
  let derivative (u : ℝ) := -(2 * longGate) / (1 - u)^2
  let integrand (w : ℝ) := log ((1 + w) / (1 - w)) / (2 * (1 - 2 * longGate - w))
  have ordered : shortGate ≤ 1 - 2 * longGate := by linarith
  have shortLt : shortGate < 1 := by linarith
  have continuous : ContinuousOn substitution (uIcc shortGate (1 - 2 * longGate)) := by
    rw [uIcc_of_le ordered]
    intro u hu
    exact (radialSubstitution_hasDerivAt (gate := longGate) (by linarith [hu.2] : u < 1)).continuousAt.continuousWithinAt
  have differentiable (u : ℝ) (hu : u ∈ Ioo (min shortGate (1 - 2 * longGate))
      (max shortGate (1 - 2 * longGate))) : HasDerivAt substitution (derivative u) u := by
    rw [min_eq_left ordered, max_eq_right ordered] at hu
    exact radialSubstitution_hasDerivAt (by linarith [hu.2])
  have decreasing (u : ℝ) (_ : u ∈ Ioo (min shortGate (1 - 2 * longGate))
      (max shortGate (1 - 2 * longGate))) : derivative u ≤ 0 := by
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
  have start : substitution shortGate = (1 - 2 * longGate - shortGate) / (1 - shortGate) := by
    unfold substitution
    field_simp [show 1 - shortGate ≠ 0 by linarith]
    ring
  have finish : substitution (1 - 2 * longGate) = 0 := by
    unfold substitution
    rw [show 1 - (1 - 2 * longGate) = 2 * longGate by ring, div_self (by positivity : 2 * longGate ≠ 0), sub_self]
  calc
    _ = (∫ u in shortGate..(1 - 2 * longGate), longGateDensity (1 - u) longGate longGate / u) / 4 := by
      rw [radialB, intervalIntegral.integral_of_le ordered]
    _ = -(∫ u in shortGate..(1 - 2 * longGate), (integrand ∘ substitution) u * derivative u) := by
      rw [← intervalIntegral.integral_div, ← intervalIntegral.integral_neg]
      apply intervalIntegral.integral_congr_Ioo_of_le ordered
      intro u hu
      have uPos := shortPos.trans hu.1
      have support : longGate + longGate < 1 - u := by linarith [hu.2]
      have oneSub : 0 < 1 - u := by linarith
      have ratioPos : 0 < (1 - u - longGate) / longGate := div_pos (by linarith) longPos
      change longGateDensity (1 - u) longGate longGate / u / 4 =
        -(integrand (substitution u) * derivative u)
      rw [longGateDensity, ite_eq_left support, ← div_mul_div_comm, Real.log_mul ratioPos.ne' ratioPos.ne']
      have ratio : (1 + substitution u) / (1 - substitution u) = (1 - u - longGate) / longGate := by
        have denominator : 1 - substitution u = (2 * longGate) / (1 - u) := by unfold substitution; ring
        rw [denominator]
        unfold substitution
        field_simp [uPos.ne', longPos.ne', oneSub.ne']
        ring
      have remainder : 1 - 2 * longGate - substitution u = (2 * longGate * u) / (1 - u) := by
        unfold substitution
        field_simp [oneSub.ne']
        ring
      unfold integrand derivative
      rw [ratio, remainder]
      field_simp [longPos.ne', uPos.ne', oneSub.ne']
      ring
    _ = -(∫ w in substitution shortGate..substitution (1 - 2 * longGate), integrand w) := by
      rw [intervalIntegral.integral_comp_mul_deriv_of_deriv_nonpos continuous differentiable decreasing]
    _ = _ := by
      rw [start, finish, intervalIntegral.integral_symm]
      simp [integrand]

#print axioms radialB_at_one_eq_logRatio

end ChenSections.MiddleRevised
