import OrdinaryDirectedExp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic

namespace UnifiedSievePilot

/-- For a positive harmonic coordinate, a two-sided rational interval for the
coordinate bounds the exact fourth-order hyperbolic remainder. -/
theorem tail_five_kernel_upper_of_bounds {value lower upper expLower expUpper : ℝ}
    (lowerNonnegative : 0 ≤ lower) (valueLower : lower ≤ value)
    (valueUpper : value ≤ upper) (expLowerPositive : 0 < expLower)
    (expLowerBound : expLower ≤ Real.exp lower) (expUpperBound : Real.exp upper ≤ expUpper) :
    Real.cosh value - 1 - value ^ 2 / 2 ≤
      (expUpper + 1 / expLower) / 2 - 1 - lower ^ 2 / 2 := by
  have valueExpUpper := (Real.exp_le_exp.mpr valueUpper).trans expUpperBound
  have valueExpLower := expLowerBound.trans (Real.exp_le_exp.mpr valueLower)
  have valueExpNeg : Real.exp (-value) ≤ 1 / expLower := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le expLowerPositive valueExpLower
  have squareLower := pow_le_pow_left₀ lowerNonnegative valueLower 2
  rw [Real.cosh_eq]
  linarith only [valueExpUpper, valueExpNeg, squareLower]

/-- Exact rational Taylor certificate for a last-prime harmonic endpoint. -/
theorem tail_five_kernel_rational_upper {value : ℝ} (lower upper cap : ℚ)
    (lowerNonnegative : 0 ≤ lower) (lowerSmall : lower ≤ 3)
    (upperNonnegative : 0 ≤ upper) (upperSmall : upper ≤ 3)
    (valueLower : (lower : ℝ) ≤ value) (valueUpper : value ≤ (upper : ℝ))
    (seriesPositive : 0 < (ordinaryRationalExp lower 3 12).1)
    (certificate : ((ordinaryRationalExp upper 3 12).2 +
      1 / (ordinaryRationalExp lower 3 12).1) / 2 - 1 - lower ^ 2 / 2 ≤ cap) :
    Real.cosh value - 1 - value ^ 2 / 2 ≤ (cap : ℝ) := by
  have lowerBound := ordinaryRationalExp_sound lowerNonnegative lowerSmall
    (scale := 3) (terms := 12) (by decide) (by decide)
  have upperBound := ordinaryRationalExp_sound upperNonnegative upperSmall
    (scale := 3) (terms := 12) (by decide) (by decide)
  exact (tail_five_kernel_upper_of_bounds (by exact_mod_cast lowerNonnegative)
    valueLower valueUpper (by exact_mod_cast seriesPositive) lowerBound.1 upperBound.2).trans
    (by exact_mod_cast certificate)

/-- The left endpoint caps for the three last-prime groups at `L=280`. The
six coordinate intervals are explicit hypotheses coming from directed logarithms. -/
theorem tail_five_group_caps_at_280 {firstLeft firstRight secondLeft secondRight thirdLeft thirdRight : ℝ}
    (firstLeftBox : firstLeft ∈ Set.Icc 2.263 2.264)
    (firstRightBox : firstRight ∈ Set.Icc 1.996 1.997)
    (secondLeftBox : secondLeft ∈ Set.Icc 1.964 1.965)
    (secondRightBox : secondRight ∈ Set.Icc 1.849 1.850)
    (thirdLeftBox : thirdLeft ∈ Set.Icc 1.832 1.833)
    (thirdRightBox : thirdRight ∈ Set.Icc 1.546 1.547) :
    (Real.cosh firstLeft - 1 - firstLeft ^ 2 / 2 ≤ 1.303) ∧
    (Real.cosh firstRight - 1 - firstRight ^ 2 / 2 ≤ 0.760) ∧
    (Real.cosh secondLeft - 1 - secondLeft ^ 2 / 2 ≤ 0.710) ∧
    (Real.cosh secondRight - 1 - secondRight ^ 2 / 2 ≤ 0.550) ∧
    (Real.cosh thirdLeft - 1 - thirdLeft ^ 2 / 2 ≤ 0.530) ∧
    (Real.cosh thirdRight - 1 - thirdRight ^ 2 / 2 ≤ 0.262) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact_mod_cast tail_five_kernel_rational_upper 2.263 2.264 1.303
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by exact_mod_cast firstLeftBox.1) (by exact_mod_cast firstLeftBox.2)
      (by decide +kernel) (by decide +kernel)
  · exact_mod_cast tail_five_kernel_rational_upper 1.996 1.997 0.760
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by exact_mod_cast firstRightBox.1) (by exact_mod_cast firstRightBox.2)
      (by decide +kernel) (by decide +kernel)
  · exact_mod_cast tail_five_kernel_rational_upper 1.964 1.965 0.710
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by exact_mod_cast secondLeftBox.1) (by exact_mod_cast secondLeftBox.2)
      (by decide +kernel) (by decide +kernel)
  · exact_mod_cast tail_five_kernel_rational_upper 1.849 1.850 0.550
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by exact_mod_cast secondRightBox.1) (by exact_mod_cast secondRightBox.2)
      (by decide +kernel) (by decide +kernel)
  · exact_mod_cast tail_five_kernel_rational_upper 1.832 1.833 0.530
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by exact_mod_cast thirdLeftBox.1) (by exact_mod_cast thirdLeftBox.2)
      (by decide +kernel) (by decide +kernel)
  · exact_mod_cast tail_five_kernel_rational_upper 1.546 1.547 0.262
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by exact_mod_cast thirdRightBox.1) (by exact_mod_cast thirdRightBox.2)
      (by decide +kernel) (by decide +kernel)

/-- The three directed harmonic group caps need only coarse bounds for the
positive coefficient of the endpoint kernel. -/
theorem tail_five_group_price_at_280 {firstPrice secondPrice thirdPrice
    firstLeft firstRight secondLeft secondRight thirdLeft thirdRight : ℝ}
    (firstNonnegative : 0 ≤ firstPrice) (firstCap : firstPrice ≤ 0.470)
    (secondNonnegative : 0 ≤ secondPrice) (secondCap : secondPrice ≤ 0.120)
    (thirdNonnegative : 0 ≤ thirdPrice) (thirdCap : thirdPrice ≤ 0.108)
    (firstLeftCap : firstLeft ≤ 1.303) (firstRightCap : firstRight ≤ 0.760)
    (secondLeftCap : secondLeft ≤ 0.710) (secondRightCap : secondRight ≤ 0.550)
    (thirdLeftCap : thirdLeft ≤ 0.530) (thirdRightCap : thirdRight ≤ 0.262) :
    firstPrice * (7 / 12 * firstLeft + 5 / 12 * firstRight) +
      secondPrice * (0.58 * secondLeft + 0.42 * secondRight) +
      thirdPrice * (0.64 * thirdLeft + 0.36 * thirdRight) ≤ 0.650 := by
  have firstAverage : 7 / 12 * firstLeft + 5 / 12 * firstRight ≤ 1.077 := by
    linarith only [firstLeftCap, firstRightCap]
  have secondAverage : 0.58 * secondLeft + 0.42 * secondRight ≤ 0.643 := by
    linarith only [secondLeftCap, secondRightCap]
  have thirdAverage : 0.64 * thirdLeft + 0.36 * thirdRight ≤ 0.434 := by
    linarith only [thirdLeftCap, thirdRightCap]
  have firstBound := (mul_le_mul_of_nonneg_left firstAverage firstNonnegative).trans
    (mul_le_mul_of_nonneg_right firstCap (by norm_num : 0 ≤ (1.077 : ℝ)))
  have secondBound := (mul_le_mul_of_nonneg_left secondAverage secondNonnegative).trans
    (mul_le_mul_of_nonneg_right secondCap (by norm_num : 0 ≤ (0.643 : ℝ)))
  have thirdBound := (mul_le_mul_of_nonneg_left thirdAverage thirdNonnegative).trans
    (mul_le_mul_of_nonneg_right thirdCap (by norm_num : 0 ≤ (0.434 : ℝ)))
  linarith only [firstBound, secondBound, thirdBound]

/-- Conservatively enclose the exponential decay at the left endpoint using
the same rational Taylor checker as the harmonic caps. -/
theorem tail_five_decay_at_280 {level : ℝ} (levelUpper : level ≤ 0.476) :
    Real.exp (-(0.5 - level - 0.0015) * 280) ≤ 0.00184 := by
  have rational := ordinaryRationalExp_sound (argument := (6.3 : ℚ)) (scale := 7) (terms := 12)
    (by norm_num) (by norm_num) (by decide) (by decide)
  have inverseTest : (1 / 0.00184 : ℚ) ≤ (ordinaryRationalExp 6.3 7 12).1 := by decide +kernel
  have expLarge : (1 / 0.00184 : ℝ) ≤ Real.exp 6.3 := by
    have lifted : ((1 / 0.00184 : ℚ) : ℝ) ≤ ((ordinaryRationalExp 6.3 7 12).1 : ℝ) := by
      exact_mod_cast inverseTest
    convert lifted.trans rational.1 using 1 <;> norm_num
  have expSmall : Real.exp (-6.3) ≤ (0.00184 : ℝ) := by
    rw [Real.exp_neg, ← one_div]
    convert one_div_le_one_div_of_le (by norm_num : 0 < (1 / 0.00184 : ℝ)) expLarge using 1 <;> norm_num
  exact (Real.exp_le_exp.mpr (by linarith only [levelUpper])).trans expSmall

end UnifiedSievePilot

#print axioms UnifiedSievePilot.tail_five_kernel_upper_of_bounds
#print axioms UnifiedSievePilot.tail_five_group_caps_at_280
#print axioms UnifiedSievePilot.tail_five_group_price_at_280
#print axioms UnifiedSievePilot.tail_five_decay_at_280
