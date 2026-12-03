import SprintTailTerminalSingleton

namespace UnifiedSievePilot

open Real

noncomputable section

/-- Transport the rectangular count of blocks with one tested prime and
the raw count with no tested prime into the same weighted counting unit. -/
theorem sprintTailTerminal_singleton_count_le {length effective shortCount markCount isolated emptyBlock : ℝ}
    (lengthPositive : 0 < length) (shortCountLower : 1 ≤ shortCount)
    (shortCountUpper : shortCount ≤ 1.058 * exp ((3 / 32) * length) / ((3 / 32) * length))
    (markCountUpper : markCount ≤ 1.058 * exp ((21 / 80) * length) / ((21 / 80) * length))
    (isolatedUpper : isolated ≤ (exp ((3 / 32) * length) + markCount / 2) *
      shortCount * (shortCount + 1))
    (emptyUpper : emptyBlock ≤ 3 * exp ((21 / 80) * length)) :
    (isolated + 8 * emptyBlock) / exp (effective * length) ≤
      sprintTailTerminalSingletonShape effective length := by
  let shortUpper := 1.058 * exp ((3 / 32) * length) / ((3 / 32) * length)
  let longUpper := 1.058 * exp ((21 / 80) * length) / ((21 / 80) * length)
  have shortNN : 0 ≤ shortCount := by linarith only [shortCountLower]
  have shortUpperNN : 0 ≤ shortUpper := shortNN.trans shortCountUpper
  have outside : exp ((3 / 32) * length) + markCount / 2 ≤
      exp ((3 / 32) * length) + longUpper / 2 :=
    add_le_add le_rfl (div_le_div_of_nonneg_right markCountUpper (show (0 : ℝ) ≤ 2 by norm_num))
  have outsideNN : 0 ≤ exp ((3 / 32) * length) + longUpper / 2 := by
    unfold longUpper
    positivity
  have twice : shortCount + 1 ≤ 2 * shortUpper := by
    change shortCount ≤ shortUpper at shortCountUpper
    linarith only [shortCountUpper, shortCountLower]
  have rectangular := mul_le_mul
    (mul_le_mul outside shortCountUpper shortNN outsideNN) twice (by positivity) (by positivity)
  have baseline := mul_le_mul_of_nonneg_left emptyUpper (show (0 : ℝ) ≤ 8 by norm_num)
  apply (div_le_iff₀ (exp_pos _)).mpr
  calc
    _ ≤ (exp ((3 / 32) * length) + longUpper / 2) * shortUpper * (2 * shortUpper) +
        8 * (3 * exp ((21 / 80) * length)) :=
      add_le_add (isolatedUpper.trans rectangular) baseline
    _ = sprintTailTerminalSingletonShape effective length * exp (effective * length) := by
      have tripleShort : exp ((3 / 32) * length)^3 = exp (3 * (3 / 32) * length) := by
        rw [← exp_nat_mul]
        congr 1
        push_cast
        ring
      have mixed : exp ((3 / 32) * length)^2 * exp ((21 / 80) * length) =
          exp (((21 / 80) + 2 * (3 / 32)) * length) := by
        rw [← exp_nat_mul, ← exp_add]
        congr 1
        push_cast
        ring
      have cancel (rate : ℝ) : exp ((rate - effective) * length) * exp (effective * length) =
          exp (rate * length) := by
        rw [← exp_add]
        congr 1
        ring
      unfold sprintTailTerminalSingletonShape shortUpper longUpper
      simp only [add_mul, mul_assoc]
      rw [cancel, cancel, cancel, ← tripleShort, ← mixed]
      field_simp [lengthPositive.ne']
      <;> ring

#print axioms sprintTailTerminal_singleton_count_le

end

end UnifiedSievePilot
