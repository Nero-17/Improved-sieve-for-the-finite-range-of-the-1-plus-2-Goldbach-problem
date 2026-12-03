import OrdinaryDirectedLog

namespace UnifiedSievePilot

open Real

noncomputable section

/-- Price of the prime above the cutoff, separated into the unit quotient
and the two halves of the remaining logarithmic range. -/
def sprintTailOrdinaryCutoffPrice (length logRadius : ℝ) : ℝ :=
  let beyond := max 0 (logRadius - (3 / 32) * length)
  let quotient := max 0 (beyond - 1.94)
  beyond / ((3 / 32) * length) + 0.000015 +
    (quotient / (2 * (3 / 32) * length) + 0.000015) * (0.748 + 0.4665 * quotient)

theorem sprintTailOrdinaryCutoffPrice_mono {length : ℝ} (positive : 0 < length) :
    Monotone (sprintTailOrdinaryCutoffPrice length) := by
  intro left right ordered
  have beyond : max 0 (left - (3 / 32) * length) ≤ max 0 (right - (3 / 32) * length) :=
    max_le_max le_rfl (sub_le_sub_right ordered ((3 / 32) * length))
  have quotient : max 0 (max 0 (left - (3 / 32) * length) - 1.94) ≤
      max 0 (max 0 (right - (3 / 32) * length) - 1.94) :=
    max_le_max le_rfl (sub_le_sub_right beyond (1.94 : ℝ))
  unfold sprintTailOrdinaryCutoffPrice
  apply add_le_add (add_le_add_left (div_le_div_of_nonneg_right beyond (by positivity)) _) _
  apply mul_le_mul (add_le_add_left (div_le_div_of_nonneg_right quotient (by positivity)) _)
    (add_le_add_right (mul_le_mul_of_nonneg_left quotient (by norm_num)) _)
  · exact add_nonneg (by norm_num) (mul_nonneg (by norm_num) (le_max_left _ _))
  · exact add_nonneg (div_nonneg (le_max_left _ _) (by positivity)) (by norm_num)

private theorem log280_bounds : (5.63 : ℝ) ≤ log 280 ∧ log 280 ≤ 5.64 := by
  have approximation := ordinaryRationalLog_sound (input := 280) (scale := 8) (by decide) 8
  have lower : (563 / 100 : ℚ) ≤ (ordinaryRationalLog 280 8 8).1 := by decide +kernel
  have upper : (ordinaryRationalLog 280 8 8).2 ≤ (564 / 100 : ℚ) := by decide +kernel
  have lowerReal : (5.63 : ℝ) ≤ ((ordinaryRationalLog 280 8 8).1 : ℝ) := by
    have casted := (Rat.cast_le (K := ℝ)).mpr lower
    norm_num at casted ⊢
    exact casted
  have upperReal : ((ordinaryRationalLog 280 8 8).2 : ℝ) ≤ 5.64 := by
    have casted := (Rat.cast_le (K := ℝ)).mpr upper
    norm_num at casted ⊢
    exact casted
  exact ⟨lowerReal.trans approximation.1, approximation.2.trans upperReal⟩

private theorem log146_bounds : (0.37 : ℝ) ≤ log 1.46 ∧ log 1.46 ≤ 0.38 := by
  have approximation := ordinaryRationalLogStep_sound (numerator := 146) (denominator := 100)
    (by decide) (by decide) 8
  have lower : (37 / 100 : ℚ) ≤ (ordinaryRationalLogStep 146 100 8).1 := by decide +kernel
  have upper : (ordinaryRationalLogStep 146 100 8).2 ≤ (38 / 100 : ℚ) := by decide +kernel
  have lowerReal : (0.37 : ℝ) ≤ ((ordinaryRationalLogStep 146 100 8).1 : ℝ) := by
    have casted := (Rat.cast_le (K := ℝ)).mpr lower
    norm_num at casted ⊢
    exact casted
  have upperReal : ((ordinaryRationalLogStep 146 100 8).2 : ℝ) ≤ 0.38 := by
    have casted := (Rat.cast_le (K := ℝ)).mpr upper
    norm_num at casted ⊢
    exact casted
  rw [show (1.46 : ℝ) = 146 / 100 by norm_num]
  exact ⟨lowerReal.trans approximation.1, approximation.2.trans upperReal⟩

private def cutoffAtLowestMark (length : ℝ) : ℝ :=
  (0.025 * length - 2.43) / ((3 / 32) * length) + 0.000015 +
    ((0.025 * length - 4.37) / (2 * (3 / 32) * length) + 0.000015) *
      (0.748 + 0.4665 * (0.025 * length - 4.37))

private theorem cutoffAtLowestMark_le {length : ℝ} (tail : 280 ≤ length) :
    cutoffAtLowestMark length ≤ 0.273073 + 0.001556 * (length - 280) := by
  let slope : ℝ := (0.025 / (2 * (3 / 32)) + 0.000015) * 0.4665 * 0.025
  let reciprocal : ℝ := -(2.43 / (3 / 32)) - (4.37 / (2 * (3 / 32))) * (0.748 - 0.4665 * 4.37)
  have positive : 0 < length := by linarith only [tail]
  have representation : cutoffAtLowestMark length - cutoffAtLowestMark 280 =
      slope * (length - 280) + reciprocal * (1 / length - 1 / 280) := by
    unfold cutoffAtLowestMark slope reciprocal
    field_simp [positive.ne']
    <;> ring
  have reciprocalNonnegative : 0 ≤ reciprocal := by norm_num [reciprocal]
  have reciprocalTerm : reciprocal * (1 / length - 1 / 280) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos reciprocalNonnegative
      (sub_nonpos.mpr (one_div_le_one_div_of_le (by norm_num) tail))
  have linearTerm : slope * (length - 280) ≤ 0.001556 * (length - 280) :=
    mul_le_mul_of_nonneg_right (by norm_num [slope]) (sub_nonneg.mpr tail)
  have endpoint : cutoffAtLowestMark 280 ≤ 0.273073 := by norm_num [cutoffAtLowestMark]
  linarith only [representation, reciprocalTerm, linearTerm, endpoint]

/-- After the two-half cutoff price is paid, the physical ordinary
normalizer reaches the effective level needed to restore the lost chains. -/
theorem sprintTailOrdinaryNormalizer_scalar {length markLog : ℝ}
    (tail : 280 ≤ length) (markLower : (21 / 80) * length ≤ markLog) :
    let logRadius := length / 4 - markLog / 2 + log 1.46 - log length / 2
    (0.48381 * length - markLog) / 7.0292896 ≤
      0.28395 * logRadius + (0.625 - 0.266675) - sprintTailOrdinaryCutoffPrice length logRadius := by
  intro logRadius
  let lowRadius := (19 / 160) * length + log 1.46 - log length / 2
  have lengthPositive : 0 < length := by linarith only [tail]
  have logRadius_le : logRadius ≤ lowRadius := by unfold logRadius lowRadius; linarith only [markLower]
  have lengthLogLower := log280_bounds.1.trans (log_le_log (by norm_num) tail)
  have lengthLogUpper : log length ≤ 5.64 + (length - 280) / 280 := by
    have tangent := log_le_sub_one_of_pos (div_pos lengthPositive (by norm_num : (0 : ℝ) < 280))
    rw [log_div lengthPositive.ne' (by norm_num)] at tangent
    linarith only [tangent, log280_bounds.2]
  have lowBound : (19 / 160) * length + 0.37 - (5.64 + (length - 280) / 280) / 2 ≤ lowRadius := by
    unfold lowRadius
    linarith only [log146_bounds.1, lengthLogUpper]
  have cutLow : sprintTailOrdinaryCutoffPrice length lowRadius ≤ cutoffAtLowestMark length := by
    have beyond : max 0 (lowRadius - (3 / 32) * length) ≤ 0.025 * length - 2.43 := by
      apply max_le (by linarith only [tail])
      unfold lowRadius
      linarith only [log146_bounds.2, lengthLogLower]
    have quotient : max 0 (max 0 (lowRadius - (3 / 32) * length) - 1.94) ≤ 0.025 * length - 4.37 := by
      apply max_le (by linarith only [tail])
      linarith only [beyond]
    unfold sprintTailOrdinaryCutoffPrice cutoffAtLowestMark
    apply add_le_add (add_le_add_left (div_le_div_of_nonneg_right beyond (by positivity)) _) _
    apply mul_le_mul (add_le_add_left (div_le_div_of_nonneg_right quotient (by positivity)) _)
      (add_le_add_right (mul_le_mul_of_nonneg_left quotient (by norm_num)) _)
    · exact add_nonneg (by norm_num) (mul_nonneg (by norm_num) (le_max_left _ _))
    · exact add_nonneg (div_nonneg (by linarith only [tail]) (by positivity)) (by norm_num)
  have low : (0.48381 * length - (21 / 80) * length) / 7.0292896 ≤
      0.28395 * lowRadius + (0.625 - 0.266675) - sprintTailOrdinaryCutoffPrice length lowRadius := by
    have scalar : (0.48381 * length - (21 / 80) * length) / 7.0292896 ≤
        0.28395 * ((19 / 160) * length + 0.37 - (5.64 + (length - 280) / 280) / 2) +
          (0.625 - 0.266675) - (0.273073 + 0.001556 * (length - 280)) := by
      apply sub_nonneg.mp
      rw [show (0.28395 * ((19 / 160) * length + 0.37 - (5.64 + (length - 280) / 280) / 2) +
          (0.625 - 0.266675) - (0.273073 + 0.001556 * (length - 280))) -
          (0.48381 * length - (21 / 80) * length) / 7.0292896 =
            (0.28395 * ((19 / 160) * 280 + 0.37 - 5.64 / 2) + (0.625 - 0.266675) -
              0.273073 - (0.48381 * 280 - (21 / 80) * 280) / 7.0292896) +
            (0.28395 * (19 / 160 - 1 / 560) - 0.001556 - (0.48381 - 21 / 80) / 7.0292896) *
              (length - 280) by ring]
      exact add_nonneg (by norm_num) (mul_nonneg (by norm_num) (sub_nonneg.mpr tail))
    exact scalar.trans (sub_le_sub
      (add_le_add_left (mul_le_mul_of_nonneg_left lowBound (by norm_num)) _)
      (cutLow.trans (cutoffAtLowestMark_le tail)))
  have cutoff := sprintTailOrdinaryCutoffPrice_mono lengthPositive logRadius_le
  have moved : 0 ≤ (1 / (7.0292896 : ℝ) - 0.28395 / 2) * (markLog - (21 / 80) * length) :=
    mul_nonneg (by norm_num) (sub_nonneg.mpr markLower)
  calc
    _ = (0.48381 * length - (21 / 80) * length) / 7.0292896 +
        ((21 / 80) * length - markLog) / 7.0292896 := by ring
    _ ≤ (0.28395 * lowRadius + (0.625 - 0.266675) - sprintTailOrdinaryCutoffPrice length lowRadius) +
        ((21 / 80) * length - markLog) / 7.0292896 := add_le_add_left low _
    _ = (0.28395 * logRadius + (0.625 - 0.266675) - sprintTailOrdinaryCutoffPrice length lowRadius) -
        (1 / (7.0292896 : ℝ) - 0.28395 / 2) * (markLog - (21 / 80) * length) := by
      unfold lowRadius logRadius
      ring
    _ ≤ _ := (sub_le_self _ moved).trans (sub_le_sub_left cutoff _)

#print axioms sprintTailOrdinaryNormalizer_scalar

end

end UnifiedSievePilot
