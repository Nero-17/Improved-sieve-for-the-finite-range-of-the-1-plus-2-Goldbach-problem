import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

namespace UnifiedSievePilot

/-- Transport a positive-term power envelope at an anchor to an exponential-weighted
maximum. The premise is the supporting-line bound for the logarithm of the term. -/
theorem tail_power_exponential_upper {g : ℝ → ℝ}
    {anchor exponent rate length : ℝ}
    (anchorPositive : 0 < anchor) (exponentPositive : 0 < exponent)
    (ratePositive : 0 < rate) (lengthPositive : 0 < length)
    (anchorNonnegative : 0 ≤ g anchor)
    (growth : g length ≤ g anchor * Real.exp (exponent * Real.log (length / anchor))) :
    g length * Real.exp (-rate * length) ≤
      g anchor * Real.exp (exponent * (Real.log (exponent / (rate * anchor)) - 1)) := by
  have ratioPositive : 0 < rate * length / exponent := by positivity
  have ratioLog := Real.log_le_sub_one_of_pos ratioPositive
  have anchorRatioPositive : 0 < exponent / (rate * anchor) := by positivity
  have factor : length / anchor =
      (rate * length / exponent) * (exponent / (rate * anchor)) := by
    field_simp <;> ring
  have logarithm : Real.log (length / anchor) =
      Real.log (rate * length / exponent) + Real.log (exponent / (rate * anchor)) := by
    rw [factor, Real.log_mul (ne_of_gt ratioPositive) (ne_of_gt anchorRatioPositive)]
  have cancel : exponent * (rate * length / exponent) = rate * length := by
    field_simp <;> ring
  have exponentBound : exponent * Real.log (length / anchor) + -rate * length ≤
      exponent * (Real.log (exponent / (rate * anchor)) - 1) := by
    rw [logarithm, mul_add, mul_sub, mul_one]
    have multiplied := mul_le_mul_of_nonneg_left ratioLog exponentPositive.le
    rw [mul_sub, cancel, mul_one] at multiplied
    linarith only [multiplied]
  calc
    _ ≤ (g anchor * Real.exp (exponent * Real.log (length / anchor))) *
        Real.exp (-rate * length) := mul_le_mul_of_nonneg_right growth (Real.exp_pos _).le
    _ = g anchor * Real.exp (exponent * Real.log (length / anchor) + -rate * length) := by
      rw [Real.exp_add, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr exponentBound) anchorNonnegative

/-- On a half-line to the right of the power-exponential maximum, one only needs
the term value and the logarithmic supporting line at the left endpoint. -/
theorem tail_power_exponential_upper_at_left {g : ℝ → ℝ}
    {anchor exponent rate length : ℝ}
    (anchorPositive : 0 < anchor) (exponentNonnegative : 0 ≤ exponent)
    (lengthLower : anchor ≤ length) (rateLower : exponent / anchor ≤ rate)
    (anchorNonnegative : 0 ≤ g anchor)
    (growth : g length ≤ g anchor * Real.exp (exponent * Real.log (length / anchor))) :
    g length * Real.exp (-rate * length) ≤ g anchor * Real.exp (-rate * anchor) := by
  have lengthPositive := anchorPositive.trans_le lengthLower
  have ratioPositive : 0 < length / anchor := div_pos lengthPositive anchorPositive
  have ratioLog := Real.log_le_sub_one_of_pos ratioPositive
  have scaledLog := mul_le_mul_of_nonneg_left ratioLog exponentNonnegative
  have factor : exponent * (length / anchor - 1) = exponent / anchor * (length - anchor) := by
    field_simp <;> ring
  rw [factor] at scaledLog
  have scaledRate := mul_le_mul_of_nonneg_right rateLower (sub_nonneg.mpr lengthLower)
  have exponentBound : exponent * Real.log (length / anchor) + -rate * length ≤
      -rate * anchor := by nlinarith only [scaledLog, scaledRate]
  calc
    _ ≤ (g anchor * Real.exp (exponent * Real.log (length / anchor))) *
        Real.exp (-rate * length) := mul_le_mul_of_nonneg_right growth (Real.exp_pos _).le
    _ = g anchor * Real.exp (exponent * Real.log (length / anchor) + -rate * length) := by
      rw [Real.exp_add, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr exponentBound) anchorNonnegative

/-- Shifted positive reciprocal transfer used for each last-prime endpoint. -/
theorem tail_shifted_reciprocal_upper {slope shift anchor length : ℝ}
    (anchorPositive : 0 < anchor) (lengthLower : anchor ≤ length)
    (shiftNonnegative : 0 ≤ shift) (anchorDenominator : 0 < slope * anchor - shift) :
    1 / (slope * length - shift) ≤ anchor / length / (slope * anchor - shift) := by
  have lengthPositive := anchorPositive.trans_le lengthLower
  have ratioPositive : 0 < length / anchor := by positivity
  have differenceNonnegative : 0 ≤ (length - anchor) / anchor :=
    div_nonneg (sub_nonneg.mpr lengthLower) anchorPositive.le
  have displacement := mul_nonneg differenceNonnegative shiftNonnegative
  have lower : (length / anchor) * (slope * anchor - shift) ≤ slope * length - shift := by
    have identity : slope * length - shift - (length / anchor) * (slope * anchor - shift) =
        (length - anchor) / anchor * shift := by field_simp <;> ring
    linarith only [identity, displacement]
  have productPositive : 0 < (length / anchor) * (slope * anchor - shift) :=
    mul_pos ratioPositive anchorDenominator
  calc
    _ ≤ 1 / ((length / anchor) * (slope * anchor - shift)) :=
      one_div_le_one_div_of_le productPositive lower
    _ = _ := by field_simp <;> ring

/-- Remove the exponential tilt after the five physical distribution prices are
bounded by the corresponding upper entries in the supplement's late column. -/
theorem tail_distribution_of_weighted_prices {length distribution fiveFactor pairCount
    reciprocalCount harmonicTail remaining : ℝ}
    (lengthPositive : 0 < length)
    (physical : length * Real.exp (0.0015 * (length - 108)) * distribution ≤
      fiveFactor + pairCount + reciprocalCount + harmonicTail + remaining)
    (fiveFactorBound : fiveFactor ≤ 0.885318) (pairCountBound : pairCount ≤ 0.053603)
    (reciprocalCountBound : reciprocalCount ≤ 0.143780)
    (harmonicTailBound : harmonicTail ≤ 0.124338) (remainingBound : remaining ≤ 0.005963) :
    distribution ≤ 1.214 * Real.exp (-(0.0015 * (length - 108))) / length := by
  have weighted : length * Real.exp (0.0015 * (length - 108)) * distribution ≤ 1.214 := by
    linarith only [physical, fiveFactorBound, pairCountBound, reciprocalCountBound,
      harmonicTailBound, remainingBound]
  apply (le_div_iff₀ lengthPositive).mpr
  have transported := mul_le_mul_of_nonneg_right weighted
    (Real.exp_pos (-(0.0015 * (length - 108)))).le
  have cancel : Real.exp (0.0015 * (length - 108)) *
      Real.exp (-(0.0015 * (length - 108))) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  calc
    distribution * length = length * distribution * 1 := by ring
    _ = (length * Real.exp (0.0015 * (length - 108)) * distribution) *
        Real.exp (-(0.0015 * (length - 108))) := by rw [← cancel]; ring
    _ ≤ _ := transported

end UnifiedSievePilot

#print axioms UnifiedSievePilot.tail_power_exponential_upper
#print axioms UnifiedSievePilot.tail_power_exponential_upper_at_left
#print axioms UnifiedSievePilot.tail_shifted_reciprocal_upper
#print axioms UnifiedSievePilot.tail_distribution_of_weighted_prices
