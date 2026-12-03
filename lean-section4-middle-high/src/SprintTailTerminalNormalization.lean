import SprintTailTerminalRate
import SprintTailDistribution
import RowAssembly

namespace UnifiedSievePilot

open Real

noncomputable section

set_option maxHeartbeats 850000 in
/-- Put the actual conductor charge in the paper's dimensionless weighted
units. The original lower sieve volume remains an explicit input. -/
theorem sprintTailTerminal_weightedMain_of_volume {N : ℕ} {effective volume mass actual : ℝ}
    (tail : 280 ≤ log (N : ℝ)) (effectiveNonnegative : 0 ≤ effective)
    (volumePositive : 0 < volume) (massNonnegative : 0 ≤ mass)
    (volumeLower :
      ((N : ℝ) / 6) * (volume / ((3 / 32) * log (N : ℝ))) ≤ sieveScale N)
    (actualUpper :
      actual ≤ (5 / 2 : ℝ) * sqrt (N : ℝ) *
        (1.06 * ((50 / 193) * effective * log (N : ℝ))) *
        exp (effective * log (N : ℝ)) * mass) :
    log (N : ℝ) * exp (0.0015 * (log (N : ℝ) - 108)) * (actual / sieveScale N) ≤
      (1.06 * ((15 * (3 / 32) / volume) * (50 / 193) * effective * exp (-0.0015 * 108))) *
        log (N : ℝ)^3 * exp (-(1 / 2 - effective - 0.0015) * log (N : ℝ)) * mass := by
  let length := log (N : ℝ)
  let majorant := (5 / 2 : ℝ) * sqrt (N : ℝ) *
    (1.06 * ((50 / 193) * effective * length)) * exp (effective * length) * mass
  have number : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at tail)
  have castPositive : (0 : ℝ) < N := Nat.cast_pos.mpr number
  have lengthPositive : 0 < length := by linarith only [tail]
  have scalePositive : 0 < sieveScale N := sieveScale_pos number
  let denominator := ((N : ℝ) / 6) * (volume / ((3 / 32) * length))
  have denominatorPositive : 0 < denominator := by unfold denominator; positivity
  have numeratorNonnegative : 0 ≤ majorant := by unfold majorant; positivity
  have normalized :=
    (div_le_div_of_nonneg_right actualUpper scalePositive.le).trans
      (div_le_div_of_nonneg_left numeratorNonnegative denominatorPositive volumeLower)
  refine (mul_le_mul_of_nonneg_left normalized (by positivity)).trans_eq ?_
  change length * exp (0.0015 * (length - 108)) * (majorant / denominator) =
    (1.06 * ((15 * (3 / 32) / volume) * (50 / 193) * effective * exp (-0.0015 * 108))) *
      length^3 * exp (-(1 / 2 - effective - 0.0015) * length) * mass
  have sqrtEq : sqrt (N : ℝ) = exp (length / 2) := by
    rw [← log_sqrt castPositive.le, exp_log (sqrt_pos.mpr castPositive)]
  have numberEq : exp length = (N : ℝ) := exp_log castPositive
  have exponential :
      (exp (0.0015 * (length - 108)) * exp (length / 2) * exp (effective * length)) / exp length =
        exp (-0.0015 * 108) * exp (-(1 / 2 - effective - 0.0015) * length) := by
    rw [← exp_add, ← exp_add, ← exp_sub, ← exp_add]
    congr 1
    ring
  unfold majorant denominator
  rw [sqrtEq, ← numberEq]
  change length * exp (0.0015 * (length - 108)) *
      ((5 / 2 : ℝ) * exp (length / 2) * (1.06 * (50 / 193 * effective * length)) *
        exp (effective * length) * mass / (exp length / 6 * (volume / (3 / 32 * length)))) = _
  conv_lhs =>
    rw [show length * exp (0.0015 * (length - 108)) *
        ((5 / 2 : ℝ) * exp (length / 2) * (1.06 * (50 / 193 * effective * length)) *
          exp (effective * length) * mass / (exp length / 6 * (volume / (3 / 32 * length)))) =
        (1.06 * ((15 * (3 / 32) / volume) * (50 / 193) * effective)) * length^3 *
          (((exp (0.0015 * (length - 108)) * exp (length / 2) * exp (effective * length)) /
            exp length)) * mass by
      field_simp [volumePositive.ne', lengthPositive.ne', (exp_pos length).ne'] <;> ring]
  rw [exponential]
  ring

#print axioms sprintTailTerminal_weightedMain_of_volume

/-- A positive count envelope whose logarithmic slope has already passed
its maximum at 280 only needs one directed endpoint calculation. -/
theorem sprintTailTerminal_weightedMain_at_anchor {N : ℕ} {effective volume exponent actual : ℝ}
    (mass : ℝ → ℝ)
    (tail : 280 ≤ log (N : ℝ)) (effectiveNonnegative : 0 ≤ effective)
    (volumePositive : 0 < volume) (massNonnegative : 0 ≤ mass (log (N : ℝ)))
    (anchorNonnegative : 0 ≤ mass 280) (exponentNonnegative : 0 ≤ exponent)
    (contraction : exponent / 280 ≤ 1 / 2 - effective - 0.0015)
    (growth : log (N : ℝ)^3 * mass (log (N : ℝ)) ≤
      280^3 * mass 280 * exp (exponent * log (log (N : ℝ) / 280)))
    (volumeLower :
      ((N : ℝ) / 6) * (volume / ((3 / 32) * log (N : ℝ))) ≤ sieveScale N)
    (actualUpper :
      actual ≤ (5 / 2 : ℝ) * sqrt (N : ℝ) *
        (1.06 * ((50 / 193) * effective * log (N : ℝ))) *
        exp (effective * log (N : ℝ)) * mass (log (N : ℝ))) :
    log (N : ℝ) * exp (0.0015 * (log (N : ℝ) - 108)) * (actual / sieveScale N) ≤
      (1.06 * ((15 * (3 / 32) / volume) * (50 / 193) * effective * exp (-0.0015 * 108))) *
        280^3 * exp (-(1 / 2 - effective - 0.0015) * 280) * mass 280 := by
  have physical := sprintTailTerminal_weightedMain_of_volume tail effectiveNonnegative volumePositive
    massNonnegative volumeLower actualUpper
  have transport := tail_power_exponential_upper_at_left (g := fun length => length^3 * mass length)
    (by norm_num) exponentNonnegative tail contraction (by positivity) growth
  let coefficient : ℝ := 1.06 * ((15 * (3 / 32) / volume) * (50 / 193) * effective * exp (-0.0015 * 108))
  have scaled := mul_le_mul_of_nonneg_left transport (show 0 ≤ coefficient by unfold coefficient; positivity)
  exact physical.trans (by
    convert scaled using 1 <;> unfold coefficient <;> ring)

#print axioms sprintTailTerminal_weightedMain_at_anchor

end

end UnifiedSievePilot
