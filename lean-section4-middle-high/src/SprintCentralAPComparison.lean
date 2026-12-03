import SprintCentralSieve

namespace UnifiedSievePilot

open Real

/-- The allowance plus the initial ordinary-square saving bounds the chord
between the two priced early AP endpoints. -/
theorem centralDistribution_initialChord_le {length : ℝ} (lower : 90 ≤ length) (upper : length ≤ 108) :
    0.00908610 + (length - 90) / 18 * (0.01217801 - 0.00908610) ≤
      centralDistributionPrice length + 0.00205567 := by
  let offset := length - 90
  have offsetNonnegative : 0 ≤ offset := by dsimp [offset]; linarith only [lower]
  have offsetUpper : offset ≤ 18 := by dsimp [offset]; linarith only [upper]
  have lengthPositive : 0 < length := by linarith only [lower]
  have widthPositive : 0 < length - 66 := by linarith only [lower]
  have lengthShift : length = offset + 90 := by dsimp [offset]; ring
  have squareUpper : offset ^ 2 ≤ 18 ^ 2 := pow_le_pow_left₀ offsetNonnegative offsetUpper 2
  have bracket : 0 ≤ (1214103204 : ℝ) - 47902548 * offset - 309191 * offset ^ 2 := by
    nlinarith only [offsetUpper, squareUpper]
  have polynomial : 0 ≤ (292088160 : ℝ) + 1214103204 * offset -
      47902548 * offset ^ 2 - 309191 * offset ^ 3 := by
    nlinarith only [mul_nonneg offsetNonnegative bracket]
  have cross : 0 ≤ 1.157 * (length - 66) + 0.69 * (length - 108) +
      (0.00205567 - (0.00908610 + (length - 90) / 18 * (0.01217801 - 0.00908610))) *
        (length * (length - 66)) := by
    rw [lengthShift]
    convert div_nonneg polynomial (by norm_num : (0 : ℝ) ≤ 1800000000) using 1 <;> ring
  have chord : 0.00908610 + (length - 90) / 18 * (0.01217801 - 0.00908610) ≤
      (1.157 + 0.69 * (length - 108) / (length - 66)) / length + 0.00205567 := by
    apply sub_nonneg.mp
    have identity :
        (1.157 + 0.69 * (length - 108) / (length - 66)) / length + 0.00205567 -
            (0.00908610 + (length - 90) / 18 * (0.01217801 - 0.00908610)) =
          (1.157 * (length - 66) + 0.69 * (length - 108) +
            (0.00205567 - (0.00908610 + (length - 90) / 18 * (0.01217801 - 0.00908610))) *
              (length * (length - 66))) / (length * (length - 66)) := by
      field_simp [lengthPositive.ne', widthPositive.ne']
      <;> ring
    rw [identity]
    exact div_nonneg cross (mul_pos lengthPositive widthPositive).le
  have denominatorUpper : length + 0.0007 * (length - 90) * (length - 108) ≤ length := by
    have product := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 0.0007 * (length - 90) by linarith only [lower])
      (show length - 108 ≤ 0 by linarith only [upper])
    linarith only [product]
  have denominatorPositive : 0 < length + 0.0007 * (length - 90) * (length - 108) := by
    have product := mul_nonneg (show 0 ≤ length - 90 by linarith only [lower])
      (show 0 ≤ length - 108 + 18 by linarith only [lower])
    nlinarith only [product, lower]
  have numeratorNonnegative : 0 ≤ 1.157 + 0.69 * (length - 108) / (length - 66) := by
    have ratioLower : (-0.75 : ℝ) ≤ (length - 108) / (length - 66) :=
      (le_div_iff₀ widthPositive).mpr (by linarith only [lower])
    rw [mul_div_assoc]
    linarith only [ratioLower]
  apply chord.trans
  unfold centralDistributionPrice
  have quotient := div_le_div_of_nonneg_left numeratorNonnegative denominatorPositive denominatorUpper
  linarith only [quotient]

/-- The damped scalar late budget fits the same manuscript allowance. -/
theorem centralDistribution_dampedLate_le {length : ℝ} (lower : 108 ≤ length) :
    1.157 * exp (-0.0007 * (length - 108)) / length ≤ centralDistributionPrice length := by
  have lengthPositive : 0 < length := by linarith only [lower]
  have delayNonnegative : 0 ≤ 0.0007 * (length - 108) := by linarith only [lower]
  have numeratorLower : (1.157 : ℝ) ≤ 1.157 + 0.69 * (length - 108) / (length - 66) := by
    exact le_add_of_nonneg_right (div_nonneg (by linarith only [lower]) (by linarith only [lower]))
  have denominatorPositive : 0 < length + 0.0007 * (length - 90) * (length - 108) := by
    exact add_pos_of_pos_of_nonneg lengthPositive (mul_nonneg (by linarith only [lower]) (by linarith only [lower]))
  have onePlusDelay : 1 + 0.0007 * (length - 108) ≤ exp (0.0007 * (length - 108)) := by
    rw [add_comm]
    exact add_one_le_exp _
  have denominatorUpper : length + 0.0007 * (length - 90) * (length - 108) ≤
      length * exp (0.0007 * (length - 108)) := by
    calc
      _ ≤ length * (1 + 0.0007 * (length - 108)) := by
        nlinarith only [mul_nonneg (by norm_num : (0 : ℝ) ≤ 90) delayNonnegative]
      _ ≤ _ := mul_le_mul_of_nonneg_left onePlusDelay lengthPositive.le
  calc
    _ = 1.157 / (length * exp (0.0007 * (length - 108))) := by
      rw [show -0.0007 * (length - 108) = -(0.0007 * (length - 108)) by ring, exp_neg]
      field_simp [lengthPositive.ne', (exp_pos (0.0007 * (length - 108))).ne']
      <;> ring
    _ ≤ 1.157 / (length + 0.0007 * (length - 90) * (length - 108)) :=
      div_le_div_of_nonneg_left (by norm_num) denominatorPositive denominatorUpper
    _ ≤ centralDistributionPrice length := div_le_div_of_nonneg_right numeratorLower denominatorPositive.le

#print axioms centralDistribution_initialChord_le
#print axioms centralDistribution_dampedLate_le

end UnifiedSievePilot
