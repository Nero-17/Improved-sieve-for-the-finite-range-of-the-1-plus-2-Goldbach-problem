import ChenSections.SectionFour.Directed
import Mathlib

namespace UnifiedSievePilot

open ChenSections.SectionFour Real

theorem centralAbel_density_antitone {left right : ℝ} (lower : 2 ≤ left)
    (ordered : left ≤ right) : right * exp (-right / 2) ≤ left * exp (-left / 2) := by
  have leftNonneg : 0 ≤ left := by linarith only [lower]
  have compare : right ≤ left * (1 + (right - left) / 2) := by
    nlinarith only [mul_nonneg (by linarith only [lower] : 0 ≤ left - 2) (sub_nonneg.mpr ordered)]
  have exponential : left * (1 + (right - left) / 2) ≤ left * exp ((right - left) / 2) :=
    mul_le_mul_of_nonneg_left (by simpa only [add_comm] using add_one_le_exp ((right - left) / 2))
      leftNonneg
  calc
    _ ≤ (left * exp ((right - left) / 2)) * exp (-right / 2) :=
      mul_le_mul_of_nonneg_right (compare.trans exponential) (exp_pos _).le
    _ = _ := by
      rw [mul_assoc, ← exp_add, show (right - left) / 2 + -right / 2 = -left / 2 by ring]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem centralAbel_density_anchor :
    exp (-(189 / 8 : ℝ) / 2) ≤ 0.00000744 := by
  let enclosure := Directed.expRational (-(189 / 8 : ℚ) / 2)
  have valid : enclosure.valid = true := by decide +kernel
  have checked : enclosure.hi ≤ 0.00000744 := by decide +kernel
  have result := (enclosure.sound valid).2.trans (Rat.cast_le.mpr checked)
  norm_num [enclosure] at result ⊢
  exact result

/-- The simultaneous low and high Abel inflation introduced by replacing
the manuscript's .12 by the proved .13 is below 5.5 millionths. -/
theorem centralAbel_density_increase_le {length : ℝ} (lower : 90 ≤ length) :
    (1.78108 * (3 / 32) / (0.475 - 21 / 80) +
      2 * (1.78108 * (3 / 32) / (0.4838 - 65 / 192))) *
        (0.01 * ((21 / 80) * length) * exp (-((21 / 80) * length) / 2)) ≤ 0.0000055 := by
  have exponentLower : (189 / 8 : ℝ) ≤ (21 / 80) * length := by linarith only [lower]
  have maximal := centralAbel_density_antitone (by norm_num : (2 : ℝ) ≤ 189 / 8) exponentLower
  have density :
      0.01 * ((21 / 80) * length) * exp (-((21 / 80) * length) / 2) ≤ 0.00000176 := by
    linarith only [maximal, centralAbel_density_anchor]
  exact (mul_le_mul_of_nonneg_left density (by norm_num)).trans (by norm_num)

/-- The one-third saving of the low marked reciprocal correction covers the
increase from .12 to .13 in both original Abel charges. -/
theorem centralAbel_reducedCorrection_pays_density {length : ℝ} (lower : 90 ≤ length) :
    (1.78108 * (3 / 32) / (0.475 - 21 / 80) +
      2 * (1.78108 * (3 / 32) / (0.4838 - 65 / 192))) *
        (0.01 * ((21 / 80) * length) * exp (-((21 / 80) * length) / 2)) ≤
      (1.78108 * (3 / 32) / (0.475 - 21 / 80)) *
        ((1 / 3) * (1 / (exp ((3 / 32) * length) - 1))) := by
  let lowCoefficient : ℝ := 1.78108 * (3 / 32) / (0.475 - 21 / 80)
  let highCoefficient : ℝ := 1.78108 * (3 / 32) / (0.4838 - 65 / 192)
  have lengthNonnegative : 0 ≤ length := by linarith only [lower]
  have ratio : (lowCoefficient + 2 * highCoefficient) * 0.01 * (21 / 80) ≤
      (lowCoefficient * (1 / 3)) * (3 / 80) := by norm_num [lowCoefficient, highCoefficient]
  have exponential : (3 / 80) * length ≤ exp ((3 / 80) * length) := by
    linarith only [add_one_le_exp ((3 / 80) * length)]
  have lowNonnegative : 0 ≤ lowCoefficient * (1 / 3) := by norm_num [lowCoefficient]
  have combined : (lowCoefficient + 2 * highCoefficient) * 0.01 * (21 / 80) * length ≤
      (lowCoefficient * (1 / 3)) * exp ((3 / 80) * length) := by
    refine (mul_le_mul_of_nonneg_right ratio lengthNonnegative).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left exponential lowNonnegative
  have multiplied := mul_le_mul_of_nonneg_right combined (exp_pos (-((21 / 80) * length) / 2)).le
  have denominator : 0 < exp ((3 / 32) * length) - 1 := by
    exact sub_pos.mpr (one_lt_exp_iff.mpr (by linarith only [lower]))
  have finalReciprocal : exp (-((3 / 32) * length)) ≤ 1 / (exp ((3 / 32) * length) - 1) := by
    rw [exp_neg, ← one_div]
    exact div_le_div_of_nonneg_left zero_le_one denominator (by linarith only)
  have paid := mul_le_mul_of_nonneg_left finalReciprocal lowNonnegative
  rw [mul_assoc (lowCoefficient * (1 / 3)) (exp ((3 / 80) * length)) (exp (-((21 / 80) * length) / 2)), ← exp_add,
    show (3 / 80 : ℝ) * length + -((21 / 80) * length) / 2 = -((3 / 32) * length) by ring] at multiplied
  change (lowCoefficient + 2 * highCoefficient) *
      (0.01 * ((21 / 80) * length) * exp (-((21 / 80) * length) / 2)) ≤
    lowCoefficient * ((1 / 3) * (1 / (exp ((3 / 32) * length) - 1)))
  nlinarith only [multiplied, paid]

#print axioms centralAbel_density_increase_le
#print axioms centralAbel_reducedCorrection_pays_density

end UnifiedSievePilot
