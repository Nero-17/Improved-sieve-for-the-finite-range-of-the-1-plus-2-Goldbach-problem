import OrdinaryDirectedExp
import OrdinaryDirectedLog
import SprintCentralOrdinaryLargeNormalizerGrid

namespace UnifiedSievePilot

open Real Finset

noncomputable section

/-- The scalar fee after splitting off the width of the removed prime window. -/
def centralMiddleScalarFee (base width : ℝ) : ℝ :=
  let reach := max 0 (width - 1.94)
  (width - 1 + exp (-width)) / base + 0.0015 * (1 - exp (-width)) + 0.000082 +
    (reach / base + 0.0016) * (0.374 + 0.311 * reach)

private theorem centralMiddle_unit_nonnegative (width : ℝ) :
    0 ≤ width - 1 + exp (-width) := by linarith only [add_one_le_exp (-width)]

private theorem centralMiddle_unit_mono {left right : ℝ} (nonnegative : 0 ≤ left)
    (ordered : left ≤ right) :
    left - 1 + exp (-left) ≤ right - 1 + exp (-right) := by
  have expLeft : exp (-left) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr nonnegative)
  have expDifference : 0 ≤ 1 - exp (-(right - left)) := sub_nonneg.mpr
    (exp_le_one_iff.mpr (neg_nonpos.mpr (sub_nonneg.mpr ordered)))
  have tangent : 1 - exp (-(right - left)) ≤ right - left := by
    linarith only [add_one_le_exp (-(right - left))]
  have bounded := (mul_le_mul_of_nonneg_right expLeft expDifference).trans_eq (one_mul _)
  have identity : exp (-left) * (1 - exp (-(right - left))) = exp (-left) - exp (-right) := by
    rw [mul_sub, mul_one, ← exp_add]
    congr 2
    ring
  rw [identity] at bounded
  linarith only [bounded, tangent]

theorem centralMiddleScalarFee_compare {leftBase rightBase leftWidth rightWidth : ℝ}
    (basePositive : 0 < rightBase) (baseOrder : rightBase ≤ leftBase)
    (widthNonnegative : 0 ≤ leftWidth) (widthOrder : leftWidth ≤ rightWidth) :
    centralMiddleScalarFee leftBase leftWidth ≤ centralMiddleScalarFee rightBase rightWidth := by
  have unitCompared := (div_le_div_of_nonneg_left (centralMiddle_unit_nonnegative leftWidth)
    basePositive baseOrder).trans
      (div_le_div_of_nonneg_right (centralMiddle_unit_mono widthNonnegative widthOrder) basePositive.le)
  have massCompared : 1 - exp (-leftWidth) ≤ 1 - exp (-rightWidth) :=
    sub_le_sub_left (exp_le_exp.mpr (neg_le_neg widthOrder)) _
  let leftReach := max 0 (leftWidth - 1.94)
  let rightReach := max 0 (rightWidth - 1.94)
  have reachOrder : leftReach ≤ rightReach := max_le_max le_rfl (sub_le_sub_right widthOrder _)
  have reachNonnegative : 0 ≤ leftReach := le_max_left _ _
  have compared := (div_le_div_of_nonneg_left reachNonnegative basePositive baseOrder).trans
    (div_le_div_of_nonneg_right reachOrder basePositive.le)
  have nonunit : (leftReach / leftBase + 0.0016) * (0.374 + 0.311 * leftReach) ≤
      (rightReach / rightBase + 0.0016) * (0.374 + 0.311 * rightReach) := by
    apply mul_le_mul (add_le_add compared le_rfl)
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left reachOrder (by norm_num)))
    · exact add_nonneg (by norm_num) (mul_nonneg (by norm_num) reachNonnegative)
    · exact add_nonneg (div_nonneg (le_max_left _ _) basePositive.le) (by norm_num)
  change _ + _ + _ + (leftReach / leftBase + 0.0016) * (0.374 + 0.311 * leftReach) ≤
    _ + _ + _ + (rightReach / rightBase + 0.0016) * (0.374 + 0.311 * rightReach)
  exact add_le_add (add_le_add (add_le_add unitCompared
    (mul_le_mul_of_nonneg_left massCompared (by norm_num))) le_rfl) nonunit

private def centralMiddleWidthTicks : List ℕ := [
  757769, 778202, 798677, 819193, 839749, 860343, 880976, 901647, 922356, 943100, 963881, 984697,
  1005547, 1026432, 1047350, 1068302, 1089286, 1110302, 1131349, 1152427, 1173536, 1194675, 1215844, 1237042,
  1258268, 1279523, 1300805, 1322115, 1343452, 1364816, 1386206, 1407621, 1429063, 1450529, 1472020, 1493536,
  1515076, 1536639, 1558226, 1579836, 1601469, 1623125, 1644803, 1666502, 1688224, 1709966, 1731730, 1753514,
  1775320, 1797145, 1818990, 1840856, 1862740, 1884644, 1906567, 1928509, 1950470, 1972449, 1994446, 2016461,
  2038493, 2060543, 2082611, 2104695, 2126797, 2148915, 2171050, 2193201, 2215368, 2237551, 2259750, 2281964,
  2304194, 2326439, 2348699, 2370975, 2393265, 2415569, 2437888, 2460222, 2482569, 2504930, 2527306, 2549695,
  2572097, 2594513, 2616943, 2639385, 2661841, 2684309, 2706790, 2729284, 2751790, 2774309, 2796840, 2819383,
  2841938, 2864504, 2887083, 2909673, 2932275, 2954889, 2977513, 3000149, 3022796, 3045454, 3068123, 3090803,
  3113494, 3136195, 3158907, 3181629, 3204361, 3227104, 3249857, 3272619, 3295392, 3318175, 3340967, 3363770,
  3386581, 3409403, 3432234, 3455074, 3477923, 3500782, 3523650, 3546527, 3569412, 3592307, 3615211, 3638123,
  3661044, 3683974, 3706912, 3729858, 3752813, 3775777, 3798748, 3821728, 3844716, 3867712, 3890716, 3913728,
  3936748, 3959775, 3982811, 4005854, 4028904, 4051963, 4075028, 4098102, 4121182, 4144270, 4167365, 4190468,
  4213578, 4236694, 4259818, 4282949, 4306087, 4329232, 4352383, 4375541, 4398707, 4421878, 4445057, 4468242,
  4491434, 4514632, 4537837, 4561048, 4584265, 4607489, 4630719, 4653955, 4677198]

private def centralMiddleWidth (index : Fin 177) : ℚ :=
  (centralMiddleWidthTicks[index.val]! : ℚ) / 10^6

private def centralMiddleLog (n : ℕ) : ℚ × ℚ := ordinaryRationalLog n n.log2 9

private def centralMiddleFeeUpper (base width : ℚ) : ℚ :=
  let reach := max 0 (width - 1.94)
  let exponential := ordinaryRationalExp width 8 8
  (width - 1 + 1 / exponential.1) / base + 0.0015 * (1 - 1 / exponential.2) + 0.000082 +
    (reach / base + 0.0016) * (0.374 + 0.311 * reach)

private def CentralMiddleScalarCell (index : Fin 177) : Prop :=
  let left := index.val + 108
  let right := left + 1
  let w := centralMiddleWidth index
  let logRight := centralMiddleLog right
  2 ^ right.log2 ≤ right ∧ 0 ≤ w ∧ w ≤ 8 ∧
  0 < (ordinaryRationalExp w 8 8).1 ∧
  (right : ℚ) / 40 + 0.37844 - logRight.1 / 2 ≤ w ∧
  0 ≤ (7.0129 * 0.2834108 * (19 / 160) - (0.48381 - 21 / 80)) * (left : ℚ) +
    7.0129 * (0.2834108 * (0.37843 - logRight.2 / 2) + 0.3664 -
      centralMiddleFeeUpper ((3 / 32) * (left : ℚ)) w)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem centralMiddleScalarCells : ∀ index : Fin 177, CentralMiddleScalarCell index := by
  unfold CentralMiddleScalarCell
  decide +kernel

private theorem centralMiddleLogFactor :
    (0.37843 : ℝ) ≤ log 1.46 ∧ log 1.46 ≤ 0.37844 := by
  have lower : (0.37843 : ℚ) ≤ (ordinaryRationalLogStep 146 100 9).1 := by decide +kernel
  have upper : (ordinaryRationalLogStep 146 100 9).2 ≤ (0.37844 : ℚ) := by decide +kernel
  have signedLow := (Rat.cast_le (K := ℝ)).mpr lower
  have signedHigh := (Rat.cast_le (K := ℝ)).mpr upper
  norm_num at signedLow signedHigh ⊢
  have exact := ordinaryRationalLogStep_sound (numerator := 146) (denominator := 100) (by decide) (by decide) 9
  norm_num at exact
  exact ⟨signedLow.trans exact.1, exact.2.trans signedHigh⟩

private theorem centralMiddleFeeUpper_sound {base width : ℚ} (basePositive : 0 < base)
    (widthNonnegative : 0 ≤ width) (widthUpper : width ≤ 8) (expLower : 0 < (ordinaryRationalExp width 8 8).1) :
    centralMiddleScalarFee (base : ℝ) (width : ℝ) ≤ (centralMiddleFeeUpper base width : ℝ) := by
  have exponential := ordinaryRationalExp_sound widthNonnegative (by simpa using widthUpper)
    (by decide : 0 < (8 : ℕ)) (by decide : 0 < (8 : ℕ))
  let interval := ordinaryRationalExp width 8 8
  have lowerPositive : 0 < (interval.1 : ℝ) := (Rat.cast_pos (K := ℝ)).mpr expLower
  have backwardsUpper : exp (-(width : ℝ)) ≤ 1 / (interval.1 : ℝ) := by
    rw [exp_neg, ← one_div]
    exact one_div_le_one_div_of_le lowerPositive exponential.1
  have backwardsLower : 1 / (interval.2 : ℝ) ≤ exp (-(width : ℝ)) := by
    rw [exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (exp_pos _) exponential.2
  have realBasePositive : (0 : ℝ) < base := (Rat.cast_pos (K := ℝ)).mpr basePositive
  unfold centralMiddleScalarFee centralMiddleFeeUpper
  dsimp only
  push_cast [Rat.cast_max]
  norm_num
  have unitCompared : ((width : ℝ) - 1 + exp (-(width : ℝ))) / (base : ℝ) ≤
        ((width : ℝ) - 1 + 1 / (interval.1 : ℝ)) / (base : ℝ) :=
    div_le_div_of_nonneg_right (add_le_add le_rfl backwardsUpper) realBasePositive.le
  have second := mul_le_mul_of_nonneg_left (sub_le_sub_left backwardsLower (1 : ℝ))
    (by norm_num : (0 : ℝ) ≤ 0.0015)
  let reach := max (0 : ℝ) ((width : ℝ) - 1.94)
  have total := add_le_add (add_le_add (add_le_add unitCompared second) (le_refl (0.000082 : ℝ)))
    (le_refl ((reach / (base : ℝ) + 0.0016) * (0.374 + 0.311 * reach)))
  norm_num [reach, one_div] at total ⊢
  exact total

private theorem centralMiddleScalarIndex {length : ℝ} (lower : 108 ≤ length) (upper : length ≤ 285) :
    ∃ index : Fin 177, ((index.val + 108 : ℕ) : ℝ) ≤ length ∧
      length ≤ ((index.val + 109 : ℕ) : ℝ) := by
  have nonnegative : 0 ≤ length := by linarith only [lower]
  let left := min 284 ⌊length⌋₊
  have floorLower : 108 ≤ ⌊length⌋₊ := Nat.le_floor (by exact_mod_cast lower)
  have leftLower : 108 ≤ left := le_min (by decide) floorLower
  have leftUpper : left ≤ 284 := min_le_left ..
  have indexBound : left - 108 < 177 := by omega
  refine ⟨⟨left - 108, indexBound⟩, ?_, ?_⟩
  · have equal : left - 108 + 108 = left := by omega
    change ((left - 108 + 108 : ℕ) : ℝ) ≤ length
    rw [equal]
    exact (Nat.cast_le.mpr (min_le_right ..)).trans (Nat.floor_le nonnegative)
  · have equal : left - 108 + 109 = left + 1 := by omega
    change length ≤ ((left - 108 + 109 : ℕ) : ℝ)
    rw [equal]
    by_cases earlier : ⌊length⌋₊ ≤ 284
    · unfold left
      rw [min_eq_right earlier, Nat.cast_add, Nat.cast_one]
      exact (Nat.lt_floor_add_one length).le
    · unfold left
      rw [min_eq_left (le_of_not_ge earlier)]
      exact upper

/-- The worst (lowest) mark pays this certified scalar price for
all central heights from 108 through 285. -/
theorem centralMiddleScalar_at_lowMark {length : ℝ} (lower : 108 ≤ length) (upper : length ≤ 285) :
    let radiusLog := (19 / 160 : ℝ) * length + log 1.46 - log length / 2
    0.48381 * length - (21 / 80) * length ≤
      7.0129 * (0.2834108 * radiusLog + 0.3664 - centralMiddleScalarFee (3 / 32 * length)
        (max 0 (radiusLog - (3 / 32) * length))) := by
  intro radiusLog
  obtain ⟨index, lengthLeft, lengthRight⟩ := centralMiddleScalarIndex lower upper
  let left := index.val + 108
  let right := left + 1
  let width := centralMiddleWidth index
  have lengthLeft : (left : ℝ) ≤ length := lengthLeft
  have lengthRight : length ≤ (right : ℝ) := by
    have indexing : right = index.val + 109 := by unfold right left; omega
    rw [indexing]
    exact lengthRight
  have data := centralMiddleScalarCells index
  change 2 ^ right.log2 ≤ right ∧ 0 ≤ width ∧ width ≤ 8 ∧
    0 < (ordinaryRationalExp width 8 8).1 ∧
    (right : ℚ) / 40 + 0.37844 - (centralMiddleLog right).1 / 2 ≤ width ∧
    0 ≤ _ at data
  obtain ⟨dyadic, widthNN, widthMax, expPos, widthChecked, certified⟩ := data
  have logRight := ordinaryRationalLog_sound dyadic 9
  have logRightLower : ((centralMiddleLog right).1 : ℝ) ≤ log (right : ℝ) := logRight.1
  have positive : 0 < length := by linarith only [lower]
  have logLengthUpper : log length ≤ ((centralMiddleLog right).2 : ℝ) :=
    (log_le_log positive lengthRight).trans logRight.2
  have growth := centralLargeNormalizer_logIncrease (show (90 : ℝ) ≤ length by linarith only [lower]) lengthRight
  have widthSigned := (Rat.cast_le (K := ℝ)).mpr widthChecked
  push_cast at widthSigned
  norm_num at widthSigned
  have widthRNN : 0 ≤ (width : ℝ) := (Rat.cast_nonneg (K := ℝ)).mpr widthNN
  have widthBound : max 0 (radiusLog - (3 / 32) * length) ≤ (width : ℝ) := by
    apply max_le widthRNN
    unfold radiusLog
    linarith only [widthSigned, growth, lengthRight, logRightLower, centralMiddleLogFactor.2]
  have basePositive : (0 : ℚ) < (3 / 32) * (left : ℚ) := by
    have positiveLeft : 0 < left := by unfold left; omega
    positivity
  have leftPositive : (0 : ℝ) < (left : ℝ) := by
    apply Nat.cast_pos.mpr
    unfold left
    omega
  have transported := centralMiddleScalarFee_compare
    (mul_pos (by norm_num : (0 : ℝ) < 3 / 32) leftPositive)
    (mul_le_mul_of_nonneg_left lengthLeft (by norm_num : (0 : ℝ) ≤ 3 / 32))
    (le_max_left _ _) widthBound
  have checkedFee := centralMiddleFeeUpper_sound basePositive widthNN widthMax expPos
  push_cast at checkedFee
  norm_num at checkedFee
  have fee := transported.trans checkedFee
  have signed : (0 : ℝ) ≤
      (7.0129 * 0.2834108 * (19 / 160) - (0.48381 - 21 / 80)) * (left : ℝ) +
        7.0129 * (0.2834108 * (0.37843 - ((centralMiddleLog right).2 : ℝ) / 2) + 0.3664 -
          (centralMiddleFeeUpper ((3 / 32) * (left : ℚ)) width : ℝ)) := by
    have raw := (Rat.cast_le (K := ℝ)).mpr certified
    push_cast at raw
    dsimp only [left, right, width]
    push_cast
    norm_num at raw ⊢
    exact raw
  unfold radiusLog at fee ⊢
  linarith only [signed, lengthLeft, logLengthUpper, centralMiddleLogFactor.1, fee]

#print axioms centralMiddleScalar_at_lowMark

end

end UnifiedSievePilot
