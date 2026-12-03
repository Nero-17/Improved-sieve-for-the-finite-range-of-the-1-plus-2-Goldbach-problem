import SwitchedBitmapWindow
import SwitchedBitmapCertificates

namespace UnifiedSievePilot

open Real

private theorem startCompare {rate atAnchor length bound : ℝ} (rateNonneg : 0 ≤ rate)
    (anchorBefore : atAnchor ≤ length) (check : bound ≤ exp (rate * atAnchor)) :
    bound ≤ exp (rate * length) :=
  check.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_left anchorBefore rateNonneg))

private theorem endCompare {rate atAnchor length bound : ℝ} (rateNonneg : 0 ≤ rate)
    (anchorAfter : length ≤ atAnchor) (check : exp (rate * atAnchor) ≤ bound) :
    exp (rate * length) ≤ bound :=
  (exp_le_exp.mpr (mul_le_mul_of_nonneg_left anchorAfter rateNonneg)).trans check

private theorem switchedBitmap_shortStart {length : ℝ} (left : 46.43 ≤ length) (right : length ≤ 46.67) :
    (76 : ℝ) ≤ exp ((3 / 32) * length) := by
  have gate := (switched_pilot_geometry left right).2.2.1
  have rewritten : 77 < exp ((3 / 32) * length) := by convert gate using 2 <;> ring
  exact (by norm_num : (76 : ℝ) ≤ 77).trans rewritten.le

/-- Both off-diagonal short-window prices from the actual odd-prime sums. -/
theorem switchedBitmapPilot_spacing {length : ℝ} (left : 46.43 ≤ length) (right : length ≤ 46.67)
    {conductor : ℕ} (conductorOdd : Odd conductor) :
    ((conductor : ℝ) * switchedShortPairSum (switchedShortWindow (3 / 32) (77 / 288) length) conductor ≤
      exp ((77 / 288) * length) * (0.230 * 1.0499685558494)) ∧
    ((conductor : ℝ) * switchedShortPairSum (switchedShortWindow (77 / 288) (17 / 48) length) conductor ≤
      exp ((17 / 48) * length) * (0.450 * 0.2831673914306)) := by
  have firstLower := startCompare (by norm_num) left switchedBitmap_firstLeftFloor
  have firstUpper := endCompare (by norm_num) right switchedBitmap_firstRightRoof
  have secondLower := startCompare (by norm_num) left switchedBitmap_secondLeftFloor
  have secondUpper := endCompare (by norm_num) right switchedBitmap_secondRightRoof
  exact ⟨switchedBitmap_window_spacing (lowerUpper := 246120) (switchedBitmap_shortStart left right)
      firstUpper (by decide) firstLower (by norm_num) switchedSpacingFirstTicks
      (by norm_num [switchedBitmapRootScale]) conductorOdd,
    switchedBitmap_window_spacing (lowerUpper := 13852250) firstLower secondUpper (by decide)
      secondLower (by norm_num) switchedSpacingSecondTicks (by norm_num [switchedBitmapRootScale]) conductorOdd⟩

/-- The same true bitmap numerator gives a sharper second-window price. -/
theorem switchedBitmapPilot_spacingSecondTight {length : ℝ} (left : 46.43 ≤ length) (right : length ≤ 46.67)
    {conductor : ℕ} (conductorOdd : Odd conductor) :
    (conductor : ℝ) * switchedShortPairSum (switchedShortWindow (77 / 288) (17 / 48) length) conductor ≤
      exp ((17 / 48) * length) * (0.413 * 0.2831673914306) :=
  switchedBitmap_window_spacing (lowerUpper := 13852250)
    (startCompare (by norm_num) left switchedBitmap_firstLeftFloor)
    (endCompare (by norm_num) right switchedBitmap_secondRightRoof) (by decide)
    (startCompare (by norm_num) left switchedBitmap_secondLeftFloor) (by norm_num)
    switchedSpacingSecondTicks (by norm_num [switchedBitmapRootScale]) conductorOdd

/-- Harmonic mass of the true short windows. The first uses the whole cell,
while four overlapping prime intervals suffice for the second. -/
theorem switchedBitmapPilot_harmonic {length : ℝ} (left : 46.43 ≤ length) (right : length ≤ 46.67) :
    ((∑ p ∈ switchedShortWindow (3 / 32) (77 / 288) length, (1 : ℝ) / p) ≤ 1.0499685558494) ∧
    ((∑ p ∈ switchedShortWindow (77 / 288) (17 / 48) length, (1 : ℝ) / p) ≤ 0.2831673914306) := by
  constructor
  · exact switchedBitmap_window_harmonic (switchedBitmap_shortStart left right)
      (endCompare (by norm_num) right switchedBitmap_firstRightRoof) (by decide)
      switchedHarmonicFirstTicks (by norm_num [markedReciprocalScale])
  · by_cases first : length ≤ 46.49
    · exact switchedBitmap_window_harmonic (startCompare (by norm_num) left switchedBitmap_firstLeftFloor)
        (endCompare (by norm_num) first switchedBitmap_secondQuarterEnd) (by decide)
        switchedHarmonicSecondFirstTicks (by norm_num [markedReciprocalScale])
    by_cases second : length ≤ 46.55
    · exact switchedBitmap_window_harmonic
        (startCompare (by norm_num) (le_of_not_ge first) switchedBitmap_secondQuarterStart)
        (endCompare (by norm_num) second switchedBitmap_secondMiddleEnd) (by decide)
        switchedHarmonicSecondSecondTicks (by norm_num [markedReciprocalScale])
    by_cases third : length ≤ 46.61
    · exact switchedBitmap_window_harmonic
        (startCompare (by norm_num) (le_of_not_ge second) switchedBitmap_secondMiddleStart)
        (endCompare (by norm_num) third switchedBitmap_secondLastEnd) (by decide)
        switchedHarmonicSecondThirdTicks (by norm_num [markedReciprocalScale])
    · exact switchedBitmap_window_harmonic
        (startCompare (by norm_num) (le_of_not_ge third) switchedBitmap_secondLastStart)
        (endCompare (by norm_num) right switchedBitmap_secondRightRoof) (by decide)
        switchedHarmonicSecondFourthTicks (by norm_num [markedReciprocalScale])

#print axioms switchedBitmapPilot_spacing
#print axioms switchedBitmapPilot_spacingSecondTight
#print axioms switchedBitmapPilot_harmonic

end UnifiedSievePilot
