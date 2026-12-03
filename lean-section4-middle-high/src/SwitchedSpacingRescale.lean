import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic

namespace UnifiedSievePilot

open Real MeasureTheory Set

theorem switchedSqrt_exp (a : ℝ) : √(exp a) = exp (a / 2) := by
  have squareExp : exp (a / 2) ^ 2 = exp a := by
    rw [← Real.exp_nat_mul]
    congr 1
    norm_num <;> ring
  rw [← squareExp, Real.sqrt_sq (Real.exp_pos _).le]

set_option maxHeartbeats 1000000 in
/-- Change variables from physical primes to the logarithmic short window. -/
theorem switchedSpacing_rescale {lower upper length : ℝ} (lowerPositive : 0 < lower)
    (ordered : lower ≤ upper) (lengthPositive : 0 < length) :
    (∫ t in exp (lower * length)..exp (upper * length),
      1 / (√(exp (upper * length)) * √t * log t)) =
    ∫ v in 0..(upper - lower), exp (-length * v / 2) / (upper - v) := by
  let substitution (v : ℝ) := exp ((upper - v) * length)
  let substitutionDerivative (v : ℝ) := -length * exp ((upper - v) * length)
  let density (t : ℝ) := 1 / (√(exp (upper * length)) * √t * log t)
  have differenceNonnegative : 0 ≤ upper - lower := sub_nonneg.mpr ordered
  have subAtLower : substitution (upper - lower) = exp (lower * length) := by
    dsimp [substitution]
    congr 1
    ring
  have subAtUpper : substitution 0 = exp (upper * length) := by simp [substitution]
  have subDerivative (v : ℝ) : HasDerivAt substitution (substitutionDerivative v) v := by
    have h := ((((hasDerivAt_id' v).const_sub upper).mul_const length).exp)
    convert h using 1
    simp [substitutionDerivative]
    <;> ring
  have subCont : Continuous substitutionDerivative := by unfold substitutionDerivative; fun_prop
  have positiveImage (t : ℝ) (member : t ∈ substitution '' uIcc (upper - lower) 0) : 1 < t := by
    obtain ⟨v, position, value⟩ := member
    rw [uIcc_comm, uIcc_of_le differenceNonnegative] at position
    have inside : 0 < upper - v := by linarith [position.2]
    rw [← value, ← exp_zero]
    exact exp_lt_exp.mpr (mul_pos inside lengthPositive)
  have densityCont : ContinuousOn density (substitution '' uIcc (upper - lower) 0) := by
    have component : ContinuousOn (fun t : ℝ => √(exp (upper * length)) * √t)
        (substitution '' uIcc (upper - lower) 0) := by fun_prop
    have logCont : ContinuousOn log (substitution '' uIcc (upper - lower) 0) := by
      intro t member
      have hp : 0 < t := by linarith [positiveImage t member]
      exact (Real.continuousAt_log hp.ne').continuousWithinAt
    have denomNeverZero (t : ℝ) (member : t ∈ substitution '' uIcc (upper - lower) 0) :
        √(exp (upper * length)) * √t * log t ≠ 0 := by
      have hp : 0 < t := by linarith [positiveImage t member]
      exact (mul_pos (mul_pos (Real.sqrt_pos.mpr (exp_pos _)) (Real.sqrt_pos.mpr hp))
        (Real.log_pos (positiveImage t member))).ne'
    exact continuousOn_const.div (component.mul logCont) denomNeverZero
  have changed := intervalIntegral.integral_comp_mul_deriv' (a := upper - lower) (b := 0)
    (fun v _ => subDerivative v) subCont.continuousOn densityCont
  rw [subAtLower, subAtUpper] at changed
  have weightAt (v : ℝ) (position : v ∈ uIcc 0 (upper - lower)) :
      (density ∘ substitution) v * substitutionDerivative v = -(exp (-length * v / 2) / (upper - v)) := by
    rw [uIcc_of_le differenceNonnegative] at position
    have inside : 0 < upper - v := by linarith [position.2]
    have factor : exp ((upper - v) * length) =
        exp (upper * length / 2) * exp ((upper - v) * length / 2) * exp (-length * v / 2) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    dsimp [density, substitution, substitutionDerivative, Function.comp_def]
    rw [Real.log_exp, switchedSqrt_exp, switchedSqrt_exp, factor]
    field_simp [inside.ne', lengthPositive.ne', (exp_pos (upper * length / 2)).ne',
      (exp_pos ((upper - v) * length / 2)).ne']
    <;> ring
  calc
    _ = ∫ v in (upper - lower)..0, (density ∘ substitution) v * substitutionDerivative v := changed.symm
    _ = -∫ v in 0..(upper - lower), (density ∘ substitution) v * substitutionDerivative v :=
      intervalIntegral.integral_symm 0 (upper - lower)
    _ = -∫ v in 0..(upper - lower), -(exp (-length * v / 2) / (upper - v)) := by
      congr 1
      exact intervalIntegral.integral_congr weightAt
    _ = _ := by rw [intervalIntegral.integral_neg, neg_neg]

#print axioms switchedSpacing_rescale

end UnifiedSievePilot
