import SprintTailOrdinaryCutoffReciprocal
import SprintTailTerminalBlockPrice
import SprintTailDistributionOptional

namespace UnifiedSievePilot

open Real Finset

noncomputable section

theorem sprintTailTerminal_childMass_le_card {children : Finset ℕ}
    (large : ∀ p ∈ children, 3 ≤ p) : sprintTailTerminalChildMass children ≤ (children.card : ℝ) + 1 := by
  have nn : 0 ≤ ∑ p ∈ children, ordinaryPrimeDensity p := by
    apply sum_nonneg
    intro p hp
    have three : (3 : ℝ) ≤ p := by exact_mod_cast large p hp
    unfold ordinaryPrimeDensity
    exact div_nonneg zero_le_one (by linarith only [three])
  unfold sprintTailTerminalChildMass sprintTailTerminalChildConstant
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one, tail_optional_child_absolute_mass]
  have small : 0 ≤ min (1 : ℝ) (∑ p ∈ children, ordinaryPrimeDensity p) := le_min zero_le_one nn
  linarith only [small]

/-- The combined auxiliary column and pruning losses still fit the
original secondary allowance, even with the full raw word count. -/
theorem sprintTailTerminal_secondary_weighted {length : ℝ} (tail : 280 ≤ length) :
    length * exp (0.0015 * (length - 108)) *
      ((exp (0.476 * length) + 1) *
        ((5 / 2 : ℝ) *
          (2 + (4 / 5) * length^2 + (exp ((3 / 32) * length) + 514) * length / 4) +
          (exp ((3 / 32) * length) + 514) * length / 4) /
        ((exp length / 6) * (0.70 / ((3 / 32) * length)))) ≤ 0.004 := by
  let cutoff := exp ((3 / 32) * length)
  let number := exp length
  let denominator := (number / 6) * (0.70 / ((3 / 32) * length))
  let head := exp (0.476 * length)
  have lengthPositive : 0 < length := by linarith only [tail]
  have denomPositive : 0 < denominator := by unfold denominator number; positivity
  have cutoffLarge : 514 ≤ cutoff :=
    (by norm_num : (514 : ℝ) ≤ 10^11).trans (sprintTailOrdinaryCutoffExp_large (by linarith only [tail]))
  have cutoffOne : 1 ≤ cutoff := by linarith only [cutoffLarge]
  have heads : 1 ≤ head := one_le_exp_iff.mpr (by positivity)
  have poly : 2 + (4 / 5 : ℝ) * length^2 ≤ length^2 := by
    nlinarith only [tail, sq_nonneg (length - 280)]
  have prune : (cutoff + 514) * length / 4 ≤ cutoff * length^2 / 2 := by
    have first := mul_le_mul_of_nonneg_right (show cutoff + 514 ≤ 2 * cutoff by linarith only [cutoffLarge])
      lengthPositive.le
    have last := mul_le_mul_of_nonneg_left
      (show length ≤ length^2 by nlinarith only [tail, sq_nonneg (length - 280)])
      (show 0 ≤ cutoff by linarith only [cutoffOne])
    linarith only [first, last]
  have bracket :
      (5 / 2 : ℝ) * (2 + (4 / 5) * length^2 + (cutoff + 514) * length / 4) +
          (cutoff + 514) * length / 4 ≤ 5 * length^2 * cutoff := by
    have minProduct := mul_le_mul_of_nonneg_right cutoffOne (sq_nonneg length)
    nlinarith only [poly, prune, minProduct]
  have bound : (head + 1) *
      ((5 / 2 : ℝ) * (2 + (4 / 5) * length^2 + (cutoff + 514) * length / 4) +
        (cutoff + 514) * length / 4) ≤ 10 * head * length^2 * cutoff := by
    refine (mul_le_mul (show head + 1 ≤ 2 * head by linarith only [heads]) bracket ?_ ?_).trans_eq (by ring)
    · have nn : 0 ≤ cutoff := by linarith only [cutoffOne]
      positivity
    · linarith only [heads]
  have expWeight : exp (0.0015 * (length - 108)) ≤ exp (0.0015 * length) :=
    exp_le_exp.mpr (by linarith)
  have series := sum_le_exp_of_nonneg (show 0 ≤ 0.2 * length by positivity) 5
  norm_num [sum_range_succ, Nat.factorial] at series
  have weightPoly : length^4 ≤ 15000 * exp (0.2 * length) := by
    nlinarith only [series, lengthPositive, sq_nonneg length, pow_nonneg lengthPositive.le 3]
  have expLate := sprintTailOrdinaryCutoffExp_large (logCutoff := 0.22875 * length) (by linarith only [tail])
  change length * exp (0.0015 * (length - 108)) * (_ / denominator) ≤ _
  calc
    _ ≤ length * exp (0.0015 * length) * ((10 * head * length^2 * cutoff) / denominator) := by
      apply mul_le_mul (mul_le_mul_of_nonneg_left expWeight lengthPositive.le)
        (div_le_div_of_nonneg_right bound denomPositive.le)
      · have cutoffNN : 0 ≤ cutoff := by linarith only [cutoffOne]
        have headNN : 0 ≤ head := by linarith only [heads]
        positivity
      · positivity
    _ = (6 * (3 / 32) / 0.70 * 10) * length^4 *
        ((exp (0.0015 * length) * exp (0.476 * length) * exp ((3 / 32) * length)) / exp length) := by
      unfold head cutoff denominator number
      field_simp [lengthPositive.ne', (exp_pos length).ne'] <;> ring
    _ ≤ 10 * length^4 * exp (-0.42875 * length) := by
      rw [← exp_add, ← exp_add, ← exp_sub, show
        0.0015 * length + 0.476 * length + (3 / 32) * length - length = -0.42875 * length by ring]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) (exp_pos _).le
    _ ≤ 150000 * exp (-0.22875 * length) := by
      refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left weightPoly (by norm_num)) (exp_pos _).le).trans_eq ?_
      calc
        _ = 150000 * (exp (0.2 * length) * exp (-0.42875 * length)) := by ring
        _ = _ := by
          rw [← exp_add, show 0.2 * length + -0.42875 * length = -0.22875 * length by ring]
    _ ≤ _ := by
      rw [show -0.22875 * length = -(0.22875 * length) by ring, exp_neg, ← div_eq_mul_inv]
      exact (div_le_div_of_nonneg_left (by norm_num) (by norm_num) expLate).trans (by norm_num)

#print axioms sprintTailTerminal_secondary_weighted

end

end UnifiedSievePilot
