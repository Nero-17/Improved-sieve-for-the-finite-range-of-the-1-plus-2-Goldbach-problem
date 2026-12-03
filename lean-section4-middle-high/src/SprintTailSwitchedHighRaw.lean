import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic

namespace UnifiedSievePilot

/-- Above L=280 the original high-frequency envelope fits directly in
the final slow band even if the square-root ratio is bounded by one. -/
theorem sprintTailSwitchedHighRaw_le_of_factor {offset factor : ℝ} (offsetLower : 190 ≤ offset)
    (factorUpper : factor ≤ 1) :
    0.006765 * (1 + 0.0103 * offset) * ((1 + offset / 90) / (1 + 0.0119 * offset)) ^ 2 *
      factor /
      Real.exp (0.0216 * offset) ≤ 0.004671 / Real.exp (0.0141 * offset) := by
  have offsetNonneg : 0 ≤ offset := by linarith
  have denomPos : 0 < 1 + 0.0119 * offset := by positivity
  have ratioNonneg : 0 ≤ (1 + offset / 90) / (1 + 0.0119 * offset) := by positivity
  have ratioBound : (1 + offset / 90) / (1 + 0.0119 * offset) ≤ 0.96 := by
    apply (div_le_iff₀ denomPos).2
    linarith only [offsetLower]
  have anchorEstimate : (4 : ℝ) ≤ Real.exp 1.425 := by
    have series := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 1.425 by norm_num) 5
    norm_num [Finset.sum_range_succ, Nat.factorial] at series
    linarith only [series]
  have incrementNonneg : 0 ≤ 0.0075 * (offset - 190) :=
    mul_nonneg (by norm_num) (sub_nonneg.mpr offsetLower)
  have increment := Real.sum_le_exp_of_nonneg incrementNonneg 2
  norm_num [Finset.sum_range_succ, Nat.factorial] at increment
  have incrementExact : 1 + 0.0075 * (offset - 190) ≤ Real.exp (0.0075 * (offset - 190)) := by
    convert increment using 1 <;> norm_num
  have growth : (4 : ℝ) * (1 + 0.0075 * (offset - 190)) ≤ Real.exp (0.0075 * offset) := by
    rw [show 0.0075 * offset = 1.425 + 0.0075 * (offset - 190) by ring, Real.exp_add]
    exact mul_le_mul anchorEstimate incrementExact (by positivity) (Real.exp_pos _).le
  have price : (0.006765 : ℝ) * (1 + 0.0103 * offset) * 0.96 ^ 2 ≤
      0.004671 * Real.exp (0.0075 * offset) := by
    linarith only [growth, offsetLower]
  have numerator : (0.006765 : ℝ) * (1 + 0.0103 * offset) *
      ((1 + offset / 90) / (1 + 0.0119 * offset)) ^ 2 * factor ≤
      0.004671 * Real.exp (0.0075 * offset) := by
    refine (mul_le_mul_of_nonneg_left factorUpper (by positivity)).trans ?_
    rw [mul_one]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ratioNonneg ratioBound 2) (by positivity)).trans price
  apply (div_le_div_iff₀ (Real.exp_pos _) (Real.exp_pos _)).2
  rw [show 0.0216 * offset = 0.0141 * offset + 0.0075 * offset by ring, Real.exp_add]
  exact (mul_le_mul_of_nonneg_right numerator (Real.exp_pos _).le).trans_eq (by ring)

theorem sprintTailSwitchedHighRaw_le {offset : ℝ} (offsetLower : 190 ≤ offset) :
    0.006765 * (1 + 0.0103 * offset) * ((1 + offset / 90) / (1 + 0.0119 * offset)) ^ 2 *
      Real.sqrt ((1 + 1.43 / Real.exp (0.069 * offset)) / 2.43) /
      Real.exp (0.0216 * offset) ≤ 0.004671 / Real.exp (0.0141 * offset) := by
  apply sprintTailSwitchedHighRaw_le_of_factor offsetLower
  have extraNonneg : 0 ≤ 0.069 * offset :=
    mul_nonneg (by norm_num) (by linarith only [offsetLower])
  have exponentialGeOne : 1 ≤ Real.exp (0.069 * offset) := by
    simpa only [Real.exp_zero] using Real.exp_le_exp.mpr extraNonneg
  have mixBound : (1.43 : ℝ) / Real.exp (0.069 * offset) ≤ 1.43 := by
    apply (div_le_iff₀ (Real.exp_pos _)).2
    linarith only [exponentialGeOne]
  calc
    _ ≤ Real.sqrt 1 := by
      apply Real.sqrt_le_sqrt
      apply (div_le_iff₀ (by norm_num)).2
      linarith only [mixBound]
    _ = 1 := Real.sqrt_one

#print axioms sprintTailSwitchedHighRaw_le
#print axioms sprintTailSwitchedHighRaw_le_of_factor

end UnifiedSievePilot
