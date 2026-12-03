import SprintTailBase
import OrdinaryDirectedExp

namespace UnifiedSievePilot

open Real

noncomputable section

/-- Large-window radius of the actual squarefree ordinary Selberg square. -/
def sprintTailOrdinarySquareRadius (length : ℝ) (mark : ℕ) : ℝ :=
  1.46 * exp (length / 4 - log (mark : ℝ) / 2) / sqrt length

private theorem sprintTail_logLength_le {length : ℝ} (positive : 0 < length) :
    log length ≤ length / 16 + 3 := by
  have log16 : log (16 : ℝ) ≤ 4 := by
    rw [show (16 : ℝ) = (2 : ℝ)^4 by norm_num, log_pow]
    norm_num
    linarith only [log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  have quotient := log_le_sub_one_of_pos (div_pos positive (by norm_num : (0 : ℝ) < 16))
  rw [log_div positive.ne' (by norm_num)] at quotient
  linarith only [log16, quotient]

/-- Range, support and conductor estimates for the paper's high marked Selberg square. -/
theorem sprintTailOrdinarySquareRadius_geometry {length : ℝ} {mark : ℕ}
    (lengthLower : 280 ≤ length)
    (markLower : exp ((21 / 80) * length) ≤ (mark : ℝ))
    (markUpper : (mark : ℝ) ≤ exp ((65 / 192) * length)) :
    835 < sprintTailOrdinarySquareRadius length mark ∧
    sprintTailOrdinarySquareRadius length mark < exp (0.119 * length) ∧
    sprintTailOrdinarySquareRadius length mark < (mark : ℝ) ∧
    sprintTailOrdinarySquareRadius length mark < (exp ((3 / 32) * length)) ^ 2 ∧
    15 * (mark : ℝ) * (sprintTailOrdinarySquareRadius length mark) ^ 2 < exp (length / 2) := by
  let radius := sprintTailOrdinarySquareRadius length mark
  have lengthPositive : 0 < length := by linarith only [lengthLower]
  have markPositive : (0 : ℝ) < mark := (exp_pos _).trans_le markLower
  have sqrtPositive := sqrt_pos.mpr lengthPositive
  have radiusPositive : 0 < radius := by unfold radius sprintTailOrdinarySquareRadius; positivity
  have markLogLower := log_le_log (exp_pos _) markLower
  have markLogUpper := log_le_log markPositive markUpper
  rw [log_exp] at markLogLower markLogUpper
  have logRadius : log radius = log 1.46 + (length / 4 - log (mark : ℝ) / 2) - log length / 2 := by
    unfold radius sprintTailOrdinarySquareRadius
    rw [log_div (by positivity) sqrtPositive.ne', log_mul (by norm_num) (exp_pos _).ne',
      log_exp, log_sqrt lengthPositive.le]
  have expOneUpper : exp 1 ≤ (3 : ℝ) := by
    have enclosure := ordinaryRationalExp_sound (argument := 1) (scale := 1) (terms := 4)
      (by norm_num) (by norm_num) (by decide) (by decide)
    have rounded : ((ordinaryRationalExp 1 1 4).2 : ℝ) ≤ (3 : ℝ) :=
      Rat.cast_le.mpr (by decide +kernel)
    norm_num at enclosure
    exact enclosure.2.trans rounded
  have logLengthLower : 1 ≤ log length := (le_log_iff_exp_le lengthPositive).mpr
    (expOneUpper.trans (by linarith only [lengthLower]))
  have logFactorLower : 0 ≤ log (1.46 : ℝ) := log_nonneg (by norm_num)
  have logFactorUpper : log (1.46 : ℝ) ≤ 0.46 := by
    have estimate := log_le_sub_one_of_pos (show (0 : ℝ) < 1.46 by norm_num)
    norm_num at estimate ⊢
    exact estimate
  have radiusLower : (835 : ℝ) < radius := by
    have logLarge : 8 < log radius := by
      rw [logRadius]
      linarith only [lengthLower, logFactorLower, markLogUpper, sprintTail_logLength_le lengthPositive]
    have expLarge : (835 : ℝ) < exp 8 := by
      have expOneLower : (5 / 2 : ℝ) ≤ exp 1 := by
        have series := sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 1 by norm_num) 3
        norm_num [Finset.sum_range_succ, Nat.factorial] at series ⊢
        exact_mod_cast series
      calc
        _ < (5 / 2 : ℝ)^8 := by norm_num
        _ ≤ (exp 1)^8 := pow_le_pow_left₀ (by norm_num) expOneLower 8
        _ = _ := by rw [← exp_nat_mul]; norm_num
    simpa only [exp_log radiusPositive] using expLarge.trans (exp_lt_exp.mpr logLarge)
  have exponentialUpper : radius < exp (0.119 * length) := by
    have bound : log radius < 0.119 * length := by
      rw [logRadius]
      linarith only [lengthLower, logLengthLower, logFactorUpper, markLogLower]
    simpa only [exp_log radiusPositive] using exp_lt_exp.mpr bound
  have belowMark : radius < (mark : ℝ) :=
    exponentialUpper.trans (by rw [← exp_log markPositive]; exact exp_lt_exp.mpr (by linarith only [lengthLower, markLogLower]))
  have belowSquare : radius < (exp ((3 / 32) * length)) ^ 2 := by
    rw [← exp_nat_mul]
    exact exponentialUpper.trans (exp_lt_exp.mpr (by norm_num; linarith only [lengthLower]))
  have radiusSquare : radius ^ 2 = (1.46 : ℝ)^2 * exp (length / 2 - log (mark : ℝ)) / length := by
    unfold radius sprintTailOrdinarySquareRadius
    rw [div_pow, mul_pow, sq_sqrt lengthPositive.le, ← exp_nat_mul]
    have exponent : (2 : ℝ) * (length / 4 - log (mark : ℝ) / 2) = length / 2 - log (mark : ℝ) := by ring
    simp only [Nat.cast_ofNat, exponent]
  have conductor : 15 * (mark : ℝ) * radius ^ 2 < exp (length / 2) := by
    calc
      _ = ((15 * (1.46 : ℝ)^2) / length) * exp (length / 2) := by
        rw [radiusSquare, exp_sub, exp_log markPositive]
        field_simp [markPositive.ne', lengthPositive.ne'] <;> ring
      _ < 1 * exp (length / 2) := mul_lt_mul_of_pos_right
        ((div_lt_one lengthPositive).mpr (by norm_num; linarith only [lengthLower])) (exp_pos _)
      _ = _ := one_mul _
  exact ⟨radiusLower, exponentialUpper, belowMark, belowSquare, conductor⟩

#print axioms sprintTailOrdinarySquareRadius_geometry

end

end UnifiedSievePilot
