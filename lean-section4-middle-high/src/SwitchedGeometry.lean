import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-! The moving Selberg radius in the unified finite-range sieve. -/
namespace UnifiedSievePilot

open Real Finset

noncomputable section

def switchedRadius (length : ℝ) : ℝ :=
  exp (-4 + 19 * length / 80) *
    ((1 + exp ((length - 75) / 3)) / (49 / 30 + exp ((length - 75) / 3)))

theorem switchedRadius_pos (length : ℝ) : 0 < switchedRadius length := by
  unfold switchedRadius
  positivity

/-- Every long-prime input exceeds the actual Selberg radius, at every positive length. -/
theorem switchedRadius_lt_longGate {length : ℝ} (positive : 0 < length) :
    switchedRadius length < exp (31 * length / 96) := by
  unfold switchedRadius
  have ratio : (1 + exp ((length - 75) / 3)) / (49 / 30 + exp ((length - 75) / 3)) < 1 :=
    (div_lt_one (by positivity)).mpr (by linarith)
  exact (mul_lt_of_lt_one_right (exp_pos _) ratio).trans
    (exp_lt_exp.mpr (by linarith))

private def expTaylor (argument : ℚ) : ℚ :=
  ∑ k ∈ range 16, argument ^ k / (k.factorial : ℚ)

private def expTaylorUpper (argument : ℚ) : ℚ :=
  expTaylor argument + argument ^ 16 * 17 / ((Nat.factorial 16 : ℚ) * 16)

/-- Fixed-order positive Taylor bounds, with the argument reduced before powering. -/
private theorem exp_scaled_enclosure (argument : ℚ)
    (nonnegative : 0 ≤ argument) (atMost : argument ≤ 16) :
    ((expTaylor (argument / 16) ^ 16 : ℚ) : ℝ) ≤ exp (argument : ℝ) ∧
      exp (argument : ℝ) ≤ ((expTaylorUpper (argument / 16) ^ 16 : ℚ) : ℝ) := by
  have lower : 0 ≤ (argument : ℝ) / 16 :=
    div_nonneg (by exact_mod_cast nonnegative) (by norm_num)
  have upper : (argument : ℝ) / 16 ≤ 1 := by
    have bound : (argument : ℝ) ≤ 16 := by exact_mod_cast atMost
    linarith
  have taylorLower := Real.sum_le_exp_of_nonneg lower 16
  have taylorUpper := Real.exp_bound' lower upper (show 0 < (16 : ℕ) by decide)
  have baseLower : 0 ≤ ((expTaylor (argument / 16) : ℚ) : ℝ) := by
    unfold expTaylor
    push_cast
    apply sum_nonneg
    intro index _
    exact div_nonneg (pow_nonneg lower _) (by positivity)
  have powerIdentity : exp ((argument : ℝ) / 16) ^ 16 = exp (argument : ℝ) := by
    rw [← Real.exp_nat_mul]
    congr 1
    norm_num <;> ring
  push_cast
  rw [← powerIdentity]
  constructor
  · apply pow_le_pow_left₀ baseLower _ _
    simpa [expTaylor] using taylorLower
  · apply pow_le_pow_left₀ (exp_pos _).le _ _
    simpa [expTaylorUpper, expTaylor, show (16 : ℝ) + 1 = 17 by norm_num] using taylorUpper

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem exp_ratio_lt {argument upper : ℚ}
    (nonnegative : 0 ≤ argument) (atMost : argument ≤ 16)
    (checked : expTaylorUpper (argument / 16) ^ 16 < upper) :
    exp (argument : ℝ) < (upper : ℝ) :=
  (exp_scaled_enclosure argument nonnegative atMost).2.trans_lt (Rat.cast_lt.mpr checked)

private theorem lt_exp_ratio {argument lower : ℚ}
    (nonnegative : 0 ≤ argument) (atMost : argument ≤ 16)
    (checked : lower < expTaylor (argument / 16) ^ 16) :
    (lower : ℝ) < exp (argument : ℝ) :=
  (Rat.cast_lt.mpr checked).trans_le (exp_scaled_enclosure argument nonnegative atMost).1

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem switched_pilot_exps :
    1126 < exp (-4 + 19 * (46.43 : ℝ) / 80) ∧
    exp (-4 + 19 * (46.67 : ℝ) / 80) < 1193 ∧
    (10000 : ℝ) < exp ((75 - 46.67) / 3) ∧
    77 < exp (3 * (46.43 : ℝ) / 32) ∧ exp (3 * (46.67 : ℝ) / 32) < 80 := by
  have left := lt_exp_ratio (argument := -4 + 19 * 46.43 / 80) (lower := 1126)
    (by norm_num) (by norm_num) (by decide +kernel)
  have right := exp_ratio_lt (argument := -4 + 19 * 46.67 / 80) (upper := 1193)
    (by norm_num) (by norm_num) (by decide +kernel)
  have ratio := lt_exp_ratio (argument := (75 - 46.67) / 3) (lower := 10000)
    (by norm_num) (by norm_num) (by decide +kernel)
  have shortLeft := lt_exp_ratio (argument := 3 * 46.43 / 32) (lower := 77)
    (by norm_num) (by norm_num) (by decide +kernel)
  have shortRight := exp_ratio_lt (argument := 3 * 46.67 / 32) (upper := 80)
    (by norm_num) (by norm_num) (by decide +kernel)
  norm_num at left right ratio shortLeft shortRight ⊢
  exact ⟨left, right, ratio, shortLeft, shortRight⟩

/-- Uniform physical radius and short cutoff for the regression cell.
The endpoints certify the actual changing radius rather than a fixed substitute. -/
theorem switched_pilot_geometry {length : ℝ}
    (lower : 46.43 ≤ length) (upper : length ≤ 46.67) :
    689 < switchedRadius length ∧ switchedRadius length < 731 ∧
      77 < exp (3 * length / 32) ∧ exp (3 * length / 32) < 80 := by
  obtain ⟨leftBase, rightBase, ratioEndpoint, shortLeft, shortRight⟩ := switched_pilot_exps
  let t := exp ((length - 75) / 3)
  have tPositive : 0 < t := exp_pos _
  have tUpper : t < (1 : ℝ) / 10000 := by
    have large : (10000 : ℝ) < exp ((75 - length) / 3) :=
      ratioEndpoint.trans_le (exp_le_exp.mpr (by linarith))
    have inverse := one_div_lt_one_div_of_lt (by norm_num) large
    rw [one_div, ← Real.exp_neg] at inverse
    convert inverse using 2 <;> ring
  have baseLower : (1126 : ℝ) < exp (-4 + 19 * length / 80) :=
    leftBase.trans_le (exp_le_exp.mpr (by linarith))
  have baseUpper : exp (-4 + 19 * length / 80) < (1193 : ℝ) :=
    (exp_le_exp.mpr (by linarith)).trans_lt rightBase
  have denominatorPositive : 0 < (49 : ℝ) / 30 + t := by positivity
  have ratioLower : (1 : ℝ) / (49 / 30 + 1 / 10000) ≤
      (1 + t) / (49 / 30 + t) := by
    refine (one_div_le_one_div_of_le denominatorPositive (by linarith)).trans ?_
    exact div_le_div_of_nonneg_right (by linarith) denominatorPositive.le
  have ratioUpper : (1 + t) / (49 / 30 + t) ≤ (1 + 1 / 10000) / (49 / 30 : ℝ) := by
    exact (div_le_div_of_nonneg_right (by linarith) denominatorPositive.le).trans
      (div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith))
  refine ⟨?_, ?_, shortLeft.trans_le (exp_le_exp.mpr (by linarith)),
    (exp_le_exp.mpr (by linarith)).trans_lt shortRight⟩
  · unfold switchedRadius
    calc
      _ < (1126 : ℝ) * (1 / (49 / 30 + 1 / 10000)) := by norm_num
      _ ≤ _ := mul_le_mul baseLower.le ratioLower (by positivity) (exp_pos _).le
  · unfold switchedRadius
    calc
      _ ≤ (1193 : ℝ) * ((1 + 1 / 10000) / (49 / 30)) :=
        mul_le_mul baseUpper.le ratioUpper (by positivity) (by norm_num)
      _ < _ := by norm_num

#print axioms switchedRadius_lt_longGate
#print axioms switched_pilot_geometry

end
end UnifiedSievePilot
