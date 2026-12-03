import SamplePairedAssembly
import OrdinaryDirectedExp

namespace UnifiedSievePilot

open Finset Real

private theorem sprintTailSwitched_exp_cutoff : (10 : ℝ) ^ 10 ≤ exp 26.25 := by
  have enclosure := ordinaryRationalExp_sound (argument := (26.25 : ℚ))
    (scale := 32) (terms := 6) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have lower := enclosure.1
  norm_num [ordinaryRationalExp, Finset.sum_range_succ, Nat.factorial] at lower ⊢
  linarith only [lower]

/-- The omitted-prime refund after L=280 fits in the remaining absolute
allowance after the R015 radius change. -/
theorem sprintTailSwitched_omittedReserve {N : ℕ} (lengthLower : 280 ≤ log (N : ℝ))
    (radius : ℝ) : switchedOmittedHalfMark N radius ≤ 0.0000000006 := by
  have lengthPositive : 0 < log (N : ℝ) := by linarith only [lengthLower]
  have cutoff := sprintTailSwitched_exp_cutoff.trans
    (exp_le_exp.mpr (show (26.25 : ℝ) ≤ (3 / 32) * log (N : ℝ) by linarith only [lengthLower]))
  have price {p : ℕ} (member : p ∈ omittedSwitchedPrimes N radius) :
      1 / ((p : ℝ) - 1) ≤ (1 : ℝ) / (10 ^ 10 - 1) := by
    have above := cutoff.trans (mem_filter.mp member).2.1.le
    exact div_le_div_of_nonneg_left zero_le_one (by norm_num) (sub_le_sub_right above 1)
  have count : ((omittedSwitchedPrimes N radius).card : ℝ) ≤ 10 := by
    exact_mod_cast omittedSwitchedPrimes_card_le lengthPositive radius
  unfold switchedOmittedHalfMark
  apply (div_le_iff₀ (by norm_num)).2
  calc
    _ ≤ ∑ _p ∈ omittedSwitchedPrimes N radius, (1 : ℝ) / (10 ^ 10 - 1) :=
      sum_le_sum fun _ member => price member
    _ = ((omittedSwitchedPrimes N radius).card : ℝ) * (1 / (10 ^ 10 - 1)) := by
      simp [nsmul_eq_mul]
    _ ≤ 10 * ((1 : ℝ) / (10 ^ 10 - 1)) := mul_le_mul_of_nonneg_right count (by norm_num)
    _ ≤ _ := by norm_num

#print axioms sprintTailSwitched_omittedReserve

end UnifiedSievePilot
