import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic

namespace UnifiedSievePilot

noncomputable section

/-- The total contribution of terms of even degree at least four in
the expansion of the hyperbolic cosine. -/
def sprintTailCoshRemainder (position : ℝ) : ℝ :=
  Real.cosh position - 1 - position^2 / 2

private theorem sprintTailCoshRemainder_hasDerivAt (position : ℝ) :
    HasDerivAt sprintTailCoshRemainder (Real.sinh position - position) position := by
  have polynomial : HasDerivAt (fun x : ℝ => x ^ 2 / 2) position position := by
    convert ((hasDerivAt_id position).pow 2).div_const 2 using 1 <;> simp [id] <;> ring
  change HasDerivAt ((fun x : ℝ => Real.cosh x - 1) - (fun x : ℝ => x ^ 2 / 2))
    (Real.sinh position - position) position
  exact ((Real.hasDerivAt_cosh position).sub_const 1).sub polynomial

private theorem sprintTailCoshRemainder_prime_hasDerivAt (position : ℝ) :
    HasDerivAt (fun x : ℝ => Real.sinh x - x) (Real.cosh position - 1) position := by
  change HasDerivAt (Real.sinh - id) (Real.cosh position - 1) position
  exact (Real.hasDerivAt_sinh position).sub (hasDerivAt_id position)

/-- Multiplying the second derivative of the logarithm by the square of
the positive remainder yields a negative square. -/
theorem sprintTailCoshRemainder_Wronskian (position : ℝ) :
    sprintTailCoshRemainder position * (Real.cosh position - 1) -
        (Real.sinh position - position)^2 =
      -(2 * Real.sinh (position / 2) - position * Real.cosh (position / 2))^2 := by
  have sinhTwice : Real.sinh position =
      2 * Real.sinh (position / 2) * Real.cosh (position / 2) := by
    convert Real.sinh_two_mul (x := position / 2) using 1 <;> ring
  have coshTwice : Real.cosh position =
      Real.cosh (position / 2)^2 + Real.sinh (position / 2)^2 := by
    convert Real.cosh_two_mul (x := position / 2) using 1 <;> ring
  have coshDifference : Real.cosh position - 1 = 2 * Real.sinh (position / 2)^2 := by
    rw [coshTwice]
    nlinarith only [Real.cosh_sq_sub_sinh_sq (position / 2)]
  have coshSum : Real.cosh position + 1 = 2 * Real.cosh (position / 2)^2 := by
    rw [coshTwice]
    nlinarith only [Real.cosh_sq_sub_sinh_sq (position / 2)]
  calc
    _ = -2 * (Real.cosh position - 1) + 2 * position * Real.sinh position -
        position^2 / 2 * (Real.cosh position + 1) := by
      unfold sprintTailCoshRemainder
      nlinarith only [Real.cosh_sq_sub_sinh_sq position]
    _ = _ := by rw [coshDifference, coshSum, sinhTwice]; ring

theorem sprintTailCoshRemainder_pos {position : ℝ} (positive : 0 < position) :
    0 < sprintTailCoshRemainder position := by
  have increasing : StrictMonoOn sprintTailCoshRemainder (Set.Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _)
    · exact fun x _ => (sprintTailCoshRemainder_hasDerivAt x).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      rw [(sprintTailCoshRemainder_hasDerivAt x).deriv]
      exact sub_pos.mpr (Real.self_lt_sinh_iff.mpr hx)
  have comparison := increasing (by simp : (0 : ℝ) ∈ Set.Ici 0)
    (show position ∈ Set.Ici 0 from positive.le) positive
  simpa [sprintTailCoshRemainder] using comparison

theorem sprintTailLogCoshRemainder_hasDerivAt {position : ℝ} (positive : 0 < position) :
    HasDerivAt (fun x => Real.log (sprintTailCoshRemainder x))
      ((Real.sinh position - position) / sprintTailCoshRemainder position) position :=
  (sprintTailCoshRemainder_hasDerivAt position).log (sprintTailCoshRemainder_pos positive).ne'

private theorem sprintTailLogCoshRemainder_deriv_hasDerivAt {position : ℝ}
    (positive : 0 < position) :
    HasDerivAt (deriv fun x => Real.log (sprintTailCoshRemainder x))
      (((Real.cosh position - 1) * sprintTailCoshRemainder position -
        (Real.sinh position - position) * (Real.sinh position - position)) /
          sprintTailCoshRemainder position ^ 2) position := by
  have quotient :=
    (sprintTailCoshRemainder_prime_hasDerivAt position).div
      (sprintTailCoshRemainder_hasDerivAt position) (sprintTailCoshRemainder_pos positive).ne'
  apply quotient.congr_of_eventuallyEq
  have inPositive : position ∈ Set.Ioi (0 : ℝ) := positive
  filter_upwards [isOpen_Ioi.mem_nhds inPositive] with x hx
  exact (sprintTailLogCoshRemainder_hasDerivAt (show 0 < x from hx)).deriv

/-- The logarithm of the positive hyperbolic remainder is concave on the positive half-line. -/
theorem sprintTailLogCoshRemainder_concaveOn :
    ConcaveOn ℝ (Set.Ioi 0) (fun x => Real.log (sprintTailCoshRemainder x)) := by
  apply concaveOn_of_deriv2_nonpos (convex_Ioi _)
  · exact fun x hx => (sprintTailLogCoshRemainder_hasDerivAt hx).continuousAt.continuousWithinAt
  · exact fun x hx => (sprintTailLogCoshRemainder_hasDerivAt
      (interior_subset hx)).differentiableAt.differentiableWithinAt
  · exact fun x hx => (sprintTailLogCoshRemainder_deriv_hasDerivAt
      (interior_subset hx)).differentiableAt.differentiableWithinAt
  · intro x hx
    change deriv (deriv fun y => Real.log (sprintTailCoshRemainder y)) x ≤ 0
    rw [(sprintTailLogCoshRemainder_deriv_hasDerivAt (interior_subset hx)).deriv]
    apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
    rw [mul_comm (Real.cosh x - 1), ← pow_two, sprintTailCoshRemainder_Wronskian]
    exact neg_nonpos.mpr (sq_nonneg _)

/-- Tangent bound, including evaluations on either side of the anchor. -/
theorem sprintTailCoshRemainder_le_exp_tangent {anchor position : ℝ}
    (anchorPos : 0 < anchor) (positionPos : 0 < position) :
    sprintTailCoshRemainder position ≤ sprintTailCoshRemainder anchor *
      Real.exp (((Real.sinh anchor - anchor) / sprintTailCoshRemainder anchor) *
        (position - anchor)) := by
  have derivative := sprintTailLogCoshRemainder_hasDerivAt anchorPos
  have logBound : Real.log (sprintTailCoshRemainder position) ≤
      Real.log (sprintTailCoshRemainder anchor) +
        ((Real.sinh anchor - anchor) / sprintTailCoshRemainder anchor) * (position - anchor) := by
    rcases lt_trichotomy anchor position with ordered | equal | ordered
    · have slopeBound := sprintTailLogCoshRemainder_concaveOn.slope_le_deriv
        (show anchor ∈ Set.Ioi 0 from anchorPos) (show position ∈ Set.Ioi 0 from positionPos)
        ordered derivative.differentiableAt
      rw [slope_def_field, derivative.deriv] at slopeBound
      have compared := (div_le_iff₀ (sub_pos.mpr ordered)).mp slopeBound
      linarith only [compared]
    · subst position
      simp
    · have slopeBound := sprintTailLogCoshRemainder_concaveOn.deriv_le_slope
        (show position ∈ Set.Ioi 0 from positionPos) (show anchor ∈ Set.Ioi 0 from anchorPos)
        ordered derivative.differentiableAt
      rw [slope_def_field, derivative.deriv] at slopeBound
      have compared := (le_div_iff₀ (sub_pos.mpr ordered)).mp slopeBound
      linarith only [compared]
  have expBound := Real.exp_le_exp.mpr logBound
  simpa only [Real.exp_add, Real.exp_log (sprintTailCoshRemainder_pos positionPos),
    Real.exp_log (sprintTailCoshRemainder_pos anchorPos)] using expBound

/-- Tangent bound in the logarithmic scale occurring in the last-prime distribution cost. -/
theorem sprintTailCoshRemainder_le_power {anchorLength length anchorPosition : ℝ}
    (anchorLengthPos : 0 < anchorLength) (lengthGeAnchor : anchorLength ≤ length)
    (anchorPositionPos : 0 < anchorPosition) :
    sprintTailCoshRemainder (anchorPosition + Real.log (length / anchorLength)) ≤
      sprintTailCoshRemainder anchorPosition *
        (length / anchorLength) ^ ((Real.sinh anchorPosition - anchorPosition) /
          sprintTailCoshRemainder anchorPosition) := by
  have ratioPos : 0 < length / anchorLength :=
    div_pos (anchorLengthPos.trans_le lengthGeAnchor) anchorLengthPos
  have logRatioNonneg : 0 ≤ Real.log (length / anchorLength) :=
    Real.log_nonneg ((le_div_iff₀ anchorLengthPos).mpr (by simpa using lengthGeAnchor))
  have positionPos := add_pos_of_pos_of_nonneg anchorPositionPos logRatioNonneg
  have tangent := sprintTailCoshRemainder_le_exp_tangent anchorPositionPos positionPos
  have shift : anchorPosition + Real.log (length / anchorLength) - anchorPosition =
      Real.log (length / anchorLength) := by ring
  rw [shift] at tangent
  rw [Real.rpow_def_of_pos ratioPos]
  simpa only [mul_comm (Real.log (length / anchorLength))] using tangent

/-- The corresponding quadratic tangent, from the elementary exponential inequality. -/
theorem sprintTailShiftSquare_le_exp_tangent {anchor position : ℝ}
    (anchorPos : 0 < anchor) (positionNonneg : 0 ≤ position) :
    position^2 ≤ anchor^2 * Real.exp (2 * ((position - anchor) / anchor)) := by
  have base : position ≤ anchor * Real.exp ((position - anchor) / anchor) := by
    have bound := mul_le_mul_of_nonneg_left
      (Real.add_one_le_exp ((position - anchor) / anchor)) anchorPos.le
    have exactLeft : anchor * ((position - anchor) / anchor + 1) = position := by
      field_simp [anchorPos.ne']
      <;> ring
    rwa [exactLeft] at bound
  calc
    _ ≤ (anchor * Real.exp ((position - anchor) / anchor))^2 :=
      pow_le_pow_left₀ positionNonneg base _
    _ = _ := by
      rw [mul_pow, show (2 : ℝ) * ((position - anchor) / anchor) =
        (position - anchor) / anchor + (position - anchor) / anchor by ring, Real.exp_add]
      ring

#print axioms sprintTailLogCoshRemainder_concaveOn
#print axioms sprintTailCoshRemainder_le_exp_tangent
#print axioms sprintTailCoshRemainder_le_power
#print axioms sprintTailShiftSquare_le_exp_tangent

end

end UnifiedSievePilot
