import SprintTailBaseHighRadius
import OrdinaryDirectedExp
import OrdinaryDirectedLog

namespace UnifiedSievePilot

open Real

noncomputable section

/-- Range, support and conductor estimates for the paper's high marked Selberg square. -/
theorem sprintCentralOrdinarySquareRadius_geometry {length : ℝ} {mark : ℕ}
    (lengthLower : 90 ≤ length)
    (markLower : exp ((21 / 80) * length) ≤ (mark : ℝ))
    (markUpper : (mark : ℝ) ≤ exp ((65 / 192) * length)) :
    200 < sprintTailOrdinarySquareRadius length mark ∧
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
  have radiusLower : (200 : ℝ) < radius := by
    have logNinety : log (90 : ℝ) ≤ 4.51 := by
      have approximation := (ordinaryRationalLog_sound (input := 90) (scale := 6) (by decide) 10).2
      have numeric := (Rat.cast_le (K := ℝ)).mpr (show (ordinaryRationalLog 90 6 10).2 ≤ (451 / 100 : ℚ)
        by decide +kernel)
      norm_num at approximation numeric ⊢
      exact approximation.trans numeric
    have lengthLog : log length ≤ 4.51 + (length - 90) / 90 := by
      have tangent := log_le_sub_one_of_pos (div_pos lengthPositive (by norm_num : (0 : ℝ) < 90))
      rw [log_div lengthPositive.ne' (by norm_num)] at tangent
      linarith only [tangent, logNinety]
    have factor : 0.37 ≤ log (1.46 : ℝ) := by
      have approximation := (ordinaryRationalLogStep_sound (numerator := 146) (denominator := 100)
        (by decide) (by decide) 10).1
      have numeric := (Rat.cast_le (K := ℝ)).mpr (show (37 / 100 : ℚ) ≤ (ordinaryRationalLogStep 146 100 10).1
        by decide +kernel)
      norm_num at approximation numeric ⊢
      exact numeric.trans approximation
    have logLarge : 5.3 < log radius := by
      rw [logRadius]
      linarith only [lengthLower, factor, markLogUpper, lengthLog]
    have logSmall : log (200 : ℝ) ≤ 5.3 := by
      have approximation := (ordinaryRationalLog_sound (input := 200) (scale := 7) (by decide) 10).2
      have numeric := (Rat.cast_le (K := ℝ)).mpr (show (ordinaryRationalLog 200 7 10).2 ≤ (53 / 10 : ℚ)
        by decide +kernel)
      norm_num at approximation numeric ⊢
      exact approximation.trans numeric
    exact (log_lt_log_iff (by norm_num) radiusPositive).1 (logSmall.trans_lt logLarge)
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

#print axioms sprintCentralOrdinarySquareRadius_geometry

end

end UnifiedSievePilot
