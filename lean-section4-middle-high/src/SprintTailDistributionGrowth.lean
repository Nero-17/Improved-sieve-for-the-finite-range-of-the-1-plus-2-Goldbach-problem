import SprintTailDistribution
import SprintTailHyperbolic

namespace UnifiedSievePilot

/-- Move the actual hyperbolic kernel in (3) from a late left endpoint to
any later logarithmic length, including the length-squared prefactor. -/
theorem tail_five_kernel_decay_after_anchor {anchor length position rate : ℝ}
    (anchorPositive : 0 < anchor) (lengthLower : anchor ≤ length)
    (positionPositive : 0 < position)
    (elasticityNonnegative : 0 ≤ 2 + (Real.sinh position - position) /
      sprintTailCoshRemainder position)
    (decay : (2 + (Real.sinh position - position) /
      sprintTailCoshRemainder position) / anchor ≤ rate) :
    (length ^ 2 * sprintTailCoshRemainder (position + Real.log (length / anchor))) *
      Real.exp (-rate * length) ≤
      (anchor ^ 2 * sprintTailCoshRemainder position) * Real.exp (-rate * anchor) := by
  let elasticity := (Real.sinh position - position) / sprintTailCoshRemainder position
  have lengthPositive := anchorPositive.trans_le lengthLower
  have ratioPositive : 0 < length / anchor := div_pos lengthPositive anchorPositive
  have lengthSquare : length ^ 2 = anchor ^ 2 * Real.exp (2 * Real.log (length / anchor)) := by
    rw [show (2 : ℝ) * Real.log (length / anchor) = Real.log (length / anchor) +
      Real.log (length / anchor) by ring, Real.exp_add, Real.exp_log ratioPositive]
    field_simp <;> ring
  have tangent := sprintTailCoshRemainder_le_power anchorPositive lengthLower positionPositive
  change _ ≤ sprintTailCoshRemainder position * (length / anchor) ^ elasticity at tangent
  rw [Real.rpow_def_of_pos ratioPositive, mul_comm (Real.log (length / anchor)) elasticity] at tangent
  let kernel (x : ℝ) := x ^ 2 * sprintTailCoshRemainder (position + Real.log (x / anchor))
  have atAnchor : kernel anchor = anchor ^ 2 * sprintTailCoshRemainder position := by
    simp [kernel, anchorPositive.ne']
  have anchorNonnegative : 0 ≤ kernel anchor := by
    rw [atAnchor]
    exact mul_nonneg (sq_nonneg anchor) (sprintTailCoshRemainder_pos positionPositive).le
  have growth : kernel length ≤ kernel anchor *
      Real.exp ((2 + elasticity) * Real.log (length / anchor)) := by
    rw [atAnchor]
    calc
      _ ≤ length ^ 2 * (sprintTailCoshRemainder position * Real.exp (elasticity * Real.log (length / anchor))) :=
        mul_le_mul_of_nonneg_left tangent (sq_nonneg length)
      _ = _ := by
        rw [lengthSquare, add_mul, Real.exp_add]
        ring
  have transferred := tail_power_exponential_upper_at_left (g := kernel)
    (exponent := 2 + elasticity) anchorPositive elasticityNonnegative lengthLower decay
    anchorNonnegative growth
  rw [atAnchor] at transferred
  exact transferred

end UnifiedSievePilot

#print axioms UnifiedSievePilot.tail_five_kernel_decay_after_anchor
