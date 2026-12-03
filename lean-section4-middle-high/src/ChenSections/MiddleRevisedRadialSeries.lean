import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open MeasureTheory Real Set

namespace ChenSections.MiddleRevised

noncomputable section

private def taylorGap (cutoff x : ℝ) : ℝ :=
  x + x^3 / 3 + x^5 / (5 * (1 - cutoff^2)) - (log (1 + x) - log (1 - x)) / 2

private theorem taylorGap_hasDerivAt {cutoff x : ℝ} (cutoffNonneg : 0 ≤ cutoff) (cutoffLt : cutoff < 1)
    (nonnegative : 0 ≤ x) (belowCutoff : x ≤ cutoff) :
    HasDerivAt (taylorGap cutoff)
      (1 + x^2 + x^4 / (1 - cutoff^2) - 1 / (1 - x^2)) x := by
  have rightPos : 0 < 1 + x := by linarith
  have leftPos : 0 < 1 - x := by linarith
  have cutoffLeft : 0 < 1 - cutoff := by linarith
  have cutoffRight : 0 < 1 + cutoff := by linarith
  have cutoffProduct := mul_pos cutoffLeft cutoffRight
  have cutoffDenom : 0 < 1 - cutoff^2 := by nlinarith only [cutoffProduct]
  have horizontal : HasDerivAt (fun t : ℝ => 1 + t) 1 x := (hasDerivAt_id' x).const_add 1
  have reflected : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := (hasDerivAt_id' x).const_sub 1
  have logarithm := ((horizontal.log rightPos.ne').fun_sub (reflected.log leftPos.ne')).div_const (2 : ℝ)
  have polynomial := ((hasDerivAt_id' x).fun_add ((hasDerivAt_pow 3 x).div_const (3 : ℝ))).fun_add
    ((hasDerivAt_pow 5 x).div_const (5 * (1 - cutoff^2)))
  have derivative := polynomial.fun_sub logarithm
  have denom : 0 < 1 - x^2 := by nlinarith only [mul_pos leftPos rightPos]
  have value : 1 + 3 * x^(3 - 1 : ℕ) / 3 + 5 * x^(5 - 1 : ℕ) / (5 * (1 - cutoff^2)) -
      (1 / (1 + x) - (-1) / (1 - x)) / 2 =
      1 + x^2 + x^4 / (1 - cutoff^2) - 1 / (1 - x^2) := by
    norm_num only [Nat.reduceSub]
    field_simp [rightPos.ne', leftPos.ne', cutoffDenom.ne', denom.ne']
    ring
  unfold taylorGap
  simpa only [value, Nat.cast_ofNat, Pi.div_apply] using derivative

/-- A fifth-order upper bound for the positive half logarithmic ratio, with a fixed denominator at the cutoff. -/
theorem halfLogRatio_le_cappedPolynomial {x cutoff : ℝ}
    (nonnegative : 0 ≤ x) (belowCutoff : x ≤ cutoff) (cutoffLt : cutoff < 1) :
    log ((1 + x) / (1 - x)) / 2 ≤ x + x^3 / 3 + x^5 / (5 * (1 - cutoff^2)) := by
  have cutoffNonneg := nonnegative.trans belowCutoff
  have derivative (y : ℝ) (inside : y ∈ Icc 0 cutoff) :=
    taylorGap_hasDerivAt cutoffNonneg cutoffLt inside.1 inside.2
  have monotone : MonotoneOn (taylorGap cutoff) (Icc 0 cutoff) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact fun y hy => (derivative y hy).continuousAt.continuousWithinAt
    · exact fun y hy => (derivative y (interior_subset hy)).differentiableAt.differentiableWithinAt
    · intro y hy
      have inside : y ∈ Icc 0 cutoff := interior_subset hy
      rw [(derivative y inside).deriv]
      have left : 0 < 1 - y := by linarith [inside.2]
      have right : 0 < 1 + y := by linarith [inside.1]
      have product := mul_pos left right
      have denom : 0 < 1 - y^2 := by nlinarith only [product]
      have cutoffLeft : 0 < 1 - cutoff := by linarith
      have cutoffRight : 0 < 1 + cutoff := by linarith
      have cutoffProduct := mul_pos cutoffLeft cutoffRight
      have cutoffDenom : 0 < 1 - cutoff^2 := by nlinarith only [cutoffProduct]
      have denomOrder : 1 - cutoff^2 ≤ 1 - y^2 :=
        sub_le_sub_left (pow_le_pow_left₀ inside.1 inside.2 2) 1
      have bound : y^4 / (1 - y^2) ≤ y^4 / (1 - cutoff^2) :=
        div_le_div_of_nonneg_left (by positivity) cutoffDenom denomOrder
      have fraction : 1 / (1 - y^2) = 1 + y^2 + y^4 / (1 - y^2) := by
        field_simp [denom.ne']
        ring
      linarith only [bound, fraction]
  have value := monotone (show (0 : ℝ) ∈ Icc 0 cutoff by exact ⟨le_rfl, cutoffNonneg⟩)
    (show x ∈ Icc 0 cutoff by exact ⟨nonnegative, belowCutoff⟩) nonnegative
  have rightPos : 0 < 1 + x := by linarith
  have leftPos : 0 < 1 - x := by linarith
  rw [Real.log_div rightPos.ne' leftPos.ne']
  norm_num [taylorGap] at value
  linarith only [value]

/-- The recursively evaluated moments in the radial boundary estimate. -/
def radialSeriesMoment (remainder cutoff : ℝ) : ℕ → ℝ
  | 0 => log (remainder / (remainder - cutoff))
  | degree + 1 => remainder * radialSeriesMoment remainder cutoff degree - cutoff^(degree + 1) / (degree + 1 : ℕ)

private theorem radialSeries_integrable {remainder cutoff : ℝ} (cutoffNonneg : 0 ≤ cutoff)
    (supported : cutoff < remainder) (degree : ℕ) :
    IntervalIntegrable (fun x => x^degree / (remainder - x)) volume 0 cutoff := by
  apply ContinuousOn.intervalIntegrable_of_Icc cutoffNonneg
  intro x inside
  have denominator : 0 < remainder - x := by linarith [inside.2]
  apply ContinuousAt.continuousWithinAt
  fun_prop (disch := positivity)

/-- The closed-form recurrence is exactly the integral of each reciprocal moment. -/
theorem radialSeriesMoment_eq_integral {remainder cutoff : ℝ} (cutoffNonneg : 0 ≤ cutoff)
    (supported : cutoff < remainder) (degree : ℕ) :
    radialSeriesMoment remainder cutoff degree = ∫ x in 0..cutoff, x^degree / (remainder - x) := by
  induction degree with
  | zero =>
      have derivative (x : ℝ) (inside : x ∈ Icc 0 cutoff) :
          HasDerivAt (fun y => -log (remainder - y)) (x^0 / (remainder - x)) x := by
        have remaining : 0 < remainder - x := by linarith [inside.2]
        have shift : HasDerivAt (fun y : ℝ => remainder - y) (-1) x :=
          (hasDerivAt_id' x).const_sub remainder
        simpa [pow_zero, neg_div] using (shift.log remaining.ne').const_sub (0 : ℝ)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le cutoffNonneg
        (fun x hx => (derivative x hx).continuousAt.continuousWithinAt)
        (fun x hx => derivative x ⟨hx.1.le, hx.2.le⟩)
        (radialSeries_integrable cutoffNonneg supported 0)]
      have remainderPos : 0 < remainder := by linarith
      simp only [radialSeriesMoment, Real.log_div remainderPos.ne' (sub_pos.mpr supported).ne', sub_zero]
      ring
  | succ degree ih =>
      have identity : (∫ x in 0..cutoff, x^(degree + 1) / (remainder - x)) =
          ∫ x in 0..cutoff, remainder * (x^degree / (remainder - x)) - x^degree := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le cutoffNonneg]
        intro x hx
        change x^(degree + 1) / (remainder - x) = remainder * (x^degree / (remainder - x)) - x^degree
        rw [pow_succ]
        field_simp [show remainder - x ≠ 0 by linarith [hx.2]]
        ring
      have integrablePower : IntervalIntegrable (fun x : ℝ => x^degree) volume 0 cutoff :=
        (continuous_id.pow degree).intervalIntegrable (μ := volume) 0 cutoff
      rw [identity, intervalIntegral.integral_sub ((radialSeries_integrable cutoffNonneg supported degree).const_mul remainder)
        integrablePower, intervalIntegral.integral_const_mul, ← ih, integral_pow]
      simp [radialSeriesMoment, zero_pow (Nat.succ_ne_zero degree)]

#print axioms halfLogRatio_le_cappedPolynomial
#print axioms radialSeriesMoment_eq_integral

end

end ChenSections.MiddleRevised
