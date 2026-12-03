import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

namespace UnifiedSievePilot

open MeasureTheory Real

/-- Convexity in a form that can be checked directly on each of the two
subintervals of the short-prime spacing integral. -/
theorem switchedSpacing_reciprocal_le_chord {left right upper x : ℝ}
    (first : left ≤ x) (second : x ≤ right) (below : right < upper) :
    1 / (upper - x) ≤ (upper - left - right + x) / ((upper - left) * (upper - right)) := by
  have leftPositive : 0 < upper - left := by linarith
  have rightPositive : 0 < upper - right := by linarith
  have xPositive : 0 < upper - x := by linarith
  apply (div_le_div_iff₀ xPositive (mul_pos leftPositive rightPositive)).mpr
  nlinarith only [mul_nonneg (sub_nonneg.mpr first) (sub_nonneg.mpr second)]

/-- Exact antiderivative for each linear chord times the exponential kernel. -/
theorem switchedSpacing_expLinearIntegral (left right offset rate : ℝ) (ratePositive : 0 < rate) :
    (∫ x in left..right, exp (-rate * x) * (offset + x)) =
      ((offset + left + 1 / rate) * exp (-rate * left) -
        (offset + right + 1 / rate) * exp (-rate * right)) / rate := by
  let primitive (x : ℝ) := -(exp (-rate * x) * (offset + x + 1 / rate)) / rate
  have derivative (x : ℝ) : HasDerivAt primitive (exp (-rate * x) * (offset + x)) x := by
    have expDeriv := ((hasDerivAt_id' x).const_mul (-rate)).exp
    have affine := ((hasDerivAt_id' x).const_add offset).add_const (1 / rate)
    have combined := ((expDeriv.mul affine).neg).div_const rate
    convert combined using 1
    all_goals simp only [one_mul, mul_one, primitive] <;> field_simp [ratePositive.ne']
    <;> ring
  have continuous : Continuous (fun x : ℝ => exp (-rate * x) * (offset + x)) := by fun_prop
  calc
    _ = primitive right - primitive left := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => derivative x) (continuous.intervalIntegrable _ _)
    _ = _ := by dsimp [primitive]; ring

/-- The closed chord integral used in the short-window calculation. -/
noncomputable def switchedSpacingChordValue (left right upper rate : ℝ) : ℝ :=
  ((upper - right + 1 / rate) * exp (-rate * left) -
    (upper - left + 1 / rate) * exp (-rate * right)) /
    (rate * ((upper - left) * (upper - right)))

set_option maxHeartbeats 1000000 in
theorem switchedSpacing_chordIntegral_le {left right upper rate : ℝ}
    (ordered : left ≤ right) (below : right < upper) (ratePositive : 0 < rate) :
    (∫ x in left..right, exp (-rate * x) / (upper - x)) ≤
      switchedSpacingChordValue left right upper rate := by
  have expContinuous : Continuous (fun x : ℝ => exp (-rate * x)) := by fun_prop
  have denContinuous : Continuous (fun x : ℝ => upper - x) := by fun_prop
  have basicContinuous : ContinuousOn (fun x : ℝ => exp (-rate * x) / (upper - x)) (Set.Icc left right) :=
    expContinuous.continuousOn.div denContinuous.continuousOn (fun x member => by linarith [member.2])
  have chordContinuous : Continuous (fun x : ℝ => exp (-rate * x) * (upper - left - right + x) /
      ((upper - left) * (upper - right))) := by fun_prop
  have basicIntegrable : IntervalIntegrable (fun x : ℝ => exp (-rate * x) / (upper - x)) volume left right := by
    apply ContinuousOn.intervalIntegrable
    simpa only [Set.uIcc_of_le ordered] using basicContinuous
  have main := intervalIntegral.integral_mono_on ordered basicIntegrable (chordContinuous.intervalIntegrable _ _)
    (fun x member => by
      have point := mul_le_mul_of_nonneg_left (switchedSpacing_reciprocal_le_chord member.1 member.2 below)
        (exp_pos (-rate * x)).le
      simpa only [← mul_div_assoc, mul_one] using point)
  refine main.trans_eq ?_
  rw [intervalIntegral.integral_div, switchedSpacing_expLinearIntegral _ _ _ _ ratePositive]
  unfold switchedSpacingChordValue
  have leftPositive : 0 < upper - left := by linarith
  have rightPositive : 0 < upper - right := by linarith
  field_simp [ratePositive.ne', leftPositive.ne', rightPositive.ne']
  <;> ring

#print axioms switchedSpacing_reciprocal_le_chord
#print axioms switchedSpacing_expLinearIntegral
#print axioms switchedSpacing_chordIntegral_le

end UnifiedSievePilot
