import SprintTailBase
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

namespace UnifiedSievePilot

open Real Set MeasureTheory

noncomputable section

/-- Integrate the actual linear numerator on the two positive denominator factors. -/
theorem sprintTail_integral_linear_div {left right level constant slope : ℝ}
    (leftPositive : 0 < left) (ordered : left ≤ right) (rightBelow : right < level) :
    (∫ x in left..right, (constant + slope * x) / (x * (level - x))) =
      (constant / level) * log (right / left) +
      (constant / level + slope) * log ((level - left) / (level - right)) := by
  let primitive (x : ℝ) := (constant / level) * log x - (constant / level + slope) * log (level - x)
  have levelPositive := leftPositive.trans (ordered.trans_lt rightBelow)
  have domain (x : ℝ) (member : x ∈ uIcc left right) : 0 < x ∧ 0 < level - x := by
    rw [uIcc_of_le ordered] at member
    exact ⟨leftPositive.trans_le member.1, sub_pos.mpr (member.2.trans_lt rightBelow)⟩
  have derivative (x : ℝ) (member : x ∈ uIcc left right) :
      HasDerivAt primitive ((constant + slope * x) / (x * (level - x))) x := by
    obtain ⟨xPositive, gapPositive⟩ := domain x member
    have subtract : HasDerivAt (fun t : ℝ => level - t) (-1) x := by
      simpa only [id_eq] using (hasDerivAt_id' x).const_sub level
    have first := ((hasDerivAt_id' x).log xPositive.ne').const_mul (constant / level)
    have second := (subtract.log gapPositive.ne').const_mul (constant / level + slope)
    convert first.sub second using 1
    field_simp [xPositive.ne', gapPositive.ne', levelPositive.ne'] <;> ring
  have continuousNumerator : Continuous (fun x : ℝ => constant + slope * x) := by fun_prop
  have continuousDenominator : Continuous (fun x : ℝ => x * (level - x)) := by fun_prop
  have integrable : IntervalIntegrable (fun x : ℝ => (constant + slope * x) / (x * (level - x)))
      volume left right := by
    apply ContinuousOn.intervalIntegrable
    exact continuousNumerator.continuousOn.div continuousDenominator.continuousOn
      (fun x member => mul_ne_zero (domain x member).1.ne' (domain x member).2.ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt derivative integrable]
  dsimp [primitive]
  rw [log_div (leftPositive.trans_le ordered).ne' leftPositive.ne',
    log_div (sub_pos.mpr (ordered.trans_lt rightBelow)).ne' (sub_pos.mpr rightBelow).ne']
  ring

/-- The two exact Selberg ramp integrals give the value certified by the
rational logarithm enclosures in `sprintTailHighMarkPrincipal_le`. -/
theorem sprintTailHighMarkPrincipal_eq_actualIntegrals :
    sprintTailHighMarkPrincipal = (1.78108 * (3 / 32)) *
      ((∫ x in (21 / 80 : ℝ)..(31 / 96 : ℝ), 1 / (x * (0.4838 - x))) +
        ∫ x in (31 / 96 : ℝ)..(65 / 192 : ℝ),
          ((65 / 192 - x) / (65 / 192 - 31 / 96)) / (x * (0.4838 - x))) := by
  have first := sprintTail_integral_linear_div (left := 21 / 80) (right := 31 / 96)
    (level := 0.4838) (constant := 1) (slope := 0) (by norm_num) (by norm_num) (by norm_num)
  simp only [zero_mul, add_zero] at first
  have second := sprintTail_integral_linear_div (left := 31 / 96) (right := 65 / 192)
    (level := 0.4838) (constant := (65 / 192) / (65 / 192 - 31 / 96))
    (slope := - (1 / (65 / 192 - 31 / 96))) (by norm_num) (by norm_num) (by norm_num)
  have integrals :
      (∫ x in (31 / 96 : ℝ)..(65 / 192 : ℝ),
        ((65 / 192 - x) / (65 / 192 - 31 / 96)) / (x * (0.4838 - x))) =
        ∫ x in (31 / 96 : ℝ)..(65 / 192 : ℝ),
          (((65 / 192) / (65 / 192 - 31 / 96)) - (1 / (65 / 192 - 31 / 96)) * x) /
            (x * (0.4838 - x)) := by
    apply intervalIntegral.integral_congr
    intro x _
    ring
  simp only [neg_mul, ← sub_eq_add_neg] at second
  rw [first, integrals, second]
  unfold sprintTailHighMarkPrincipal
  have ratio : log ((31 / 96) * (0.4838 - 21 / 80) / ((21 / 80) * (0.4838 - 31 / 96))) =
      log ((31 / 96) / (21 / 80)) + log ((0.4838 - 21 / 80) / (0.4838 - 31 / 96)) := by
    rw [← log_mul (by norm_num : (31 / 96 : ℝ) / (21 / 80) ≠ 0)
      (by norm_num : (0.4838 - 21 / 80 : ℝ) / (0.4838 - 31 / 96) ≠ 0)]
    congr 1
    norm_num
  rw [ratio]
  ring

#print axioms sprintTail_integral_linear_div
#print axioms sprintTailHighMarkPrincipal_eq_actualIntegrals

end

end UnifiedSievePilot
