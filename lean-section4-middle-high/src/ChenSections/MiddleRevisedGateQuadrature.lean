import Mathlib.Analysis.Convex.Function
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

open Set

namespace ChenSections.MiddleRevised

private theorem intervalIntegral_convex_le_trapezoid {f : ℝ → ℝ} {lower upper : ℝ}
    (convex : ConvexOn ℝ (Ioi 0) f) (continuous : ContinuousOn f (Ioi 0))
    (positive : 0 < lower) (ordered : lower < upper) :
    2 * (∫ x in lower..upper, f x) ≤ (upper - lower) * (f lower + f upper) := by
  have inPositive : Icc lower upper ⊆ Ioi 0 := fun _ hx => positive.trans_le hx.1
  have integralF := (continuous.mono inPositive).intervalIntegrable_of_Icc (μ := MeasureTheory.volume) ordered.le
  have reflectedContinuous : ContinuousOn (fun x => f (lower + upper - x)) (Icc lower upper) :=
    continuous.comp ((continuous_const.sub continuous_id).continuousOn)
      (fun x hx => show 0 < lower + upper - x by linarith [hx.2])
  have reflectedIntegrable := reflectedContinuous.intervalIntegrable_of_Icc (μ := MeasureTheory.volume) ordered.le
  have reflectedIntegral : (∫ x in lower..upper, f (lower + upper - x)) = ∫ x in lower..upper, f x := by
    rw [intervalIntegral.integral_comp_sub_left,
      show lower + upper - upper = lower by ring, show lower + upper - lower = upper by ring]
  have bound (x : ℝ) (inside : x ∈ Icc lower upper) :
      f x + f (lower + upper - x) ≤ f lower + f upper := by
    have width : 0 < upper - lower := sub_pos.mpr ordered
    have leftWeight : 0 ≤ (upper - x) / (upper - lower) := div_nonneg (sub_nonneg.mpr inside.2) width.le
    have rightWeight : 0 ≤ (x - lower) / (upper - lower) := div_nonneg (sub_nonneg.mpr inside.1) width.le
    have weightsSum : (upper - x) / (upper - lower) + (x - lower) / (upper - lower) = 1 := by
      field_simp
      ring
    have endpointsPositive : 0 < upper := positive.trans ordered
    have first := convex.2 positive endpointsPositive leftWeight rightWeight weightsSum
    have second := convex.2 positive endpointsPositive rightWeight leftWeight
      (by rw [add_comm]; exact weightsSum)
    simp only [smul_eq_mul] at first second
    have point : (upper - x) / (upper - lower) * lower + (x - lower) / (upper - lower) * upper = x := by
      field_simp
      ring
    have reflection : (x - lower) / (upper - lower) * lower + (upper - x) / (upper - lower) * upper =
        lower + upper - x := by
      field_simp
      ring
    rw [point] at first
    rw [reflection] at second
    calc
      _ ≤ _ := add_le_add first second
      _ = ((upper - x) / (upper - lower) + (x - lower) / (upper - lower)) * (f lower + f upper) := by ring
      _ = _ := by rw [weightsSum, one_mul]
  have integralBound := intervalIntegral.integral_mono_on ordered.le (integralF.add reflectedIntegrable)
    (intervalIntegrable_const (c := f lower + f upper)) bound
  rw [intervalIntegral.integral_add integralF reflectedIntegrable, reflectedIntegral,
    intervalIntegral.integral_const, smul_eq_mul, ← two_mul] at integralBound
  exact integralBound

/-- Averaging a continuous convex function over two halves of a uniform gate
interval gives weights `1/4, 1/2, 1/4` at its endpoints and midpoint. -/
theorem uniform_gate_average_le_three_nodes {f : ℝ → ℝ} {lower upper : ℝ}
    (convex : ConvexOn ℝ (Ioi 0) f) (continuous : ContinuousOn f (Ioi 0))
    (positive : 0 < lower) (ordered : lower < upper) :
    (∫ x in lower..upper, f x) / (upper - lower) ≤
      f lower / 4 + f ((lower + upper) / 2) / 2 + f upper / 4 := by
  have leftOrder : lower < (lower + upper) / 2 := by linarith
  have rightOrder : (lower + upper) / 2 < upper := by linarith
  have midpointPositive := positive.trans leftOrder
  have leftIntegral : IntervalIntegrable f MeasureTheory.volume lower ((lower + upper) / 2) := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le leftOrder.le]
    exact continuous.mono (fun _ hx => positive.trans_le hx.1)
  have rightIntegral : IntervalIntegrable f MeasureTheory.volume ((lower + upper) / 2) upper := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le rightOrder.le]
    exact continuous.mono (fun _ hx => midpointPositive.trans_le hx.1)
  rw [← intervalIntegral.integral_add_adjacent_intervals leftIntegral rightIntegral]
  apply (div_le_iff₀ (sub_pos.mpr ordered)).2
  have leftBound := intervalIntegral_convex_le_trapezoid convex continuous positive leftOrder
  have rightBound := intervalIntegral_convex_le_trapezoid convex continuous midpointPositive rightOrder
  nlinarith only [leftBound, rightBound]

#print axioms uniform_gate_average_le_three_nodes

end ChenSections.MiddleRevised
