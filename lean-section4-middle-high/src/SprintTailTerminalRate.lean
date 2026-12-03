import SprintTailTerminalHeadPrice

namespace UnifiedSievePilot

open Real Finset

noncomputable section

private theorem terminal_log105_le : log (105 : ℝ) ≤ 5 := by
  have series := sum_le_exp_of_nonneg (x := 1) (by norm_num) 4
  norm_num [sum_range_succ, Nat.factorial] at series
  have base := pow_le_pow_left₀ (show 0 ≤ (8 / 3 : ℝ) by norm_num) series 5
  rw [← exp_nat_mul, mul_one] at base
  exact (log_le_iff_le_exp (by norm_num : (0 : ℝ) < 105)).mpr
    ((by norm_num : (105 : ℝ) ≤ (8 / 3)^5).trans (by exact_mod_cast base))

/-- The whole head modulus and a uniform principal-character price cost at
most six percent of the main conductor coefficient at the late anchor. -/
theorem sprintTailTerminal_spectral_coefficient {length effective : ℝ}
    (tail : 280 ≤ length) (level : 0.475 ≤ effective) :
    (50 / 193) * (effective * length + log 105) + 3 / 5 ≤
      1.06 * ((50 / 193) * effective * length) := by
  have positive : 0 ≤ effective := by linarith only [level]
  have product := mul_le_mul level tail (by norm_num : (0 : ℝ) ≤ 280) positive
  nlinarith only [product, terminal_log105_le]

/-- Lift a pointwise domination of actual auxiliary support and the common
prime removal to the uniform primitive-column coefficient used in the tail. -/
theorem sprintTailTerminal_characterPrice_at_level {N : ℕ} (bases : Finset ℕ) {effective : ℝ}
    (tail : 280 ≤ log (N : ℝ)) (level : 0.475 ≤ effective) :
    sprintTailTerminalCharacterPrice N bases (effective * log (N : ℝ) + log 105) ≤
      sqrt (N : ℝ) * (1.06 * ((50 / 193) * effective * log (N : ℝ))) +
        2 + (4 / 5) * (log (N : ℝ))^2 + (bases.card : ℝ) * log (N : ℝ) / 4 := by
  have coefficient := mul_le_mul_of_nonneg_left (sprintTailTerminal_spectral_coefficient tail level)
    (sqrt_nonneg (N : ℝ))
  unfold sprintTailTerminalCharacterPrice
  exact add_le_add (add_le_add (add_le_add coefficient le_rfl) le_rfl) le_rfl

#print axioms sprintTailTerminal_characterPrice_at_level

end

end UnifiedSievePilot
