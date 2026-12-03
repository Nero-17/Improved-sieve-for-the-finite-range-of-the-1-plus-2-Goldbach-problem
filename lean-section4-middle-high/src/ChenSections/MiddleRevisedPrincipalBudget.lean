import Mathlib.Tactic

namespace ChenSections.MiddleRevised

/-- The exact rescaled allowance for the two discrete long columns in the
Schoenfeld handoff. -/
theorem upperSwitch_longCharge_le {shortMass remainingMass scaledExcess : ℝ}
    (shortNonnegative : 0 ≤ shortMass) (shortUpper : shortMass ≤ 1.4)
    (remainingNonnegative : 0 ≤ remainingMass) (remainingUpper : remainingMass ≤ 1.3)
    (scaledExcessUpper : scaledExcess ≤ 0.000163125) :
    (3 / 2) * (4 / 27) * shortMass * remainingMass * scaledExcess ≤ 0.000065975 := by
  have multiplyMasses : shortMass * remainingMass ≤ (1.4 : ℝ) * 1.3 :=
    mul_le_mul shortUpper remainingUpper remainingNonnegative (by norm_num)
  have coefficientNonnegative : 0 ≤ (3 / 2 : ℝ) * (4 / 27) := by norm_num
  calc
    _ ≤ (3 / 2) * (4 / 27) * shortMass * remainingMass * 0.000163125 :=
      mul_le_mul_of_nonneg_left scaledExcessUpper
        (mul_nonneg (mul_nonneg coefficientNonnegative shortNonnegative) remainingNonnegative)
    _ = (3 / 2) * (4 / 27) * (shortMass * remainingMass) * 0.000163125 := by ring
    _ ≤ (3 / 2) * (4 / 27) * (1.4 * 1.3) * 0.000163125 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left multiplyMasses coefficientNonnegative)
        (by norm_num)
    _ = _ := by norm_num

/-- Combined principal-term price for the central and upper switched rows.
The multiplier is the full normalized factor including the Euler correction
and the Selberg denominator. -/
theorem upperSwitch_principalPrice_le {length multiplier continuous shortCharge longCharge principal : ℝ}
    (positiveLength : 0 < length)
    (multiplierNonnegative : 0 ≤ multiplier) (multiplierUpper : multiplier ≤ 0.759518)
    (continuousUpper : continuous ≤ 0.276287 - 1.36325 / length)
    (shortUpper : shortCharge ≤ 0.018033)
    (longUpper : longCharge ≤ 0.000065975)
    (principalUpper : principal ≤ multiplier * (continuous + shortCharge / length + longCharge) +
      (10 : ℝ)⁻¹ ^ 58) :
    principal ≤ multiplier * (0.27629 - 1.345 / length) + (10 : ℝ)⁻¹ ^ 58 + 0.00005011 := by
  have shortPart : continuous + shortCharge / length ≤ 0.27629 - 1.345 / length := by
    have together := add_le_add continuousUpper (div_le_div_of_nonneg_right shortUpper positiveLength.le)
    have slack : 0 ≤ (0.000217 : ℝ) / length := by positivity
    have difference :
        (1.36325 : ℝ) / length - 0.018033 / length - 1.345 / length = 0.000217 / length := by
      ring
    linarith only [together, slack, difference]
  have extra : multiplier * longCharge ≤ 0.00005011 := by
    calc
      _ ≤ multiplier * 0.000065975 := mul_le_mul_of_nonneg_left longUpper multiplierNonnegative
      _ ≤ (0.759518 : ℝ) * 0.000065975 :=
        mul_le_mul_of_nonneg_right multiplierUpper (by norm_num)
      _ ≤ _ := by norm_num
  have principalPart := mul_le_mul_of_nonneg_left shortPart multiplierNonnegative
  rw [mul_add] at principalUpper
  linarith only [principalUpper, principalPart, extra]

#print axioms upperSwitch_longCharge_le
#print axioms upperSwitch_principalPrice_le

end ChenSections.MiddleRevised
