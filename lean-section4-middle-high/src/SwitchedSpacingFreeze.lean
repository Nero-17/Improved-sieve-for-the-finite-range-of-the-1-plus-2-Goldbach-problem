import SwitchedSpacingChord

namespace UnifiedSievePilot

open Real MeasureTheory

private theorem spacingKernel_integrable {a b upper : ℝ} (rate : ℝ) (ordered : a ≤ b) (bBelow : b < upper) :
    IntervalIntegrable (fun v : ℝ => exp (-rate * v) / (upper - v)) volume a b := by
  have expContinuous : Continuous (fun v : ℝ => exp (-rate * v)) := by fun_prop
  have denominatorContinuous : Continuous (fun v : ℝ => upper - v) := by fun_prop
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le ordered]
  exact expContinuous.continuousOn.div denominatorContinuous.continuousOn
    (fun v member => sub_ne_zero.mpr (member.2.trans_lt bBelow).ne')

/-- The positive spacing integral decreases with the logarithmic length.
Two chord intervals then give a closed bound at the left endpoint. -/
theorem switchedSpacing_freeze_twoChords {length left mid last upper : ℝ}
    (lengthLower : left ≤ length) (leftPositive : 0 < left)
    (first : 0 ≤ mid) (second : mid ≤ last) (lastBelow : last < upper) :
    (∫ v in 0..last, exp (-(length / 2) * v) / (upper - v)) ≤
      switchedSpacingChordValue 0 mid upper (left / 2) +
        switchedSpacingChordValue mid last upper (left / 2) := by
  have whole := first.trans second
  have integrable := spacingKernel_integrable (length / 2) whole lastBelow
  have integrableLeft := spacingKernel_integrable (left / 2) whole lastBelow
  have firstHalf := spacingKernel_integrable (left / 2) first (second.trans_lt lastBelow)
  have secondHalf := spacingKernel_integrable (left / 2) second lastBelow
  have positiveComparison := intervalIntegral.integral_mono_on whole integrable integrableLeft
    (fun v member => by
      apply div_le_div_of_nonneg_right _ (sub_nonneg.mpr (member.2.trans lastBelow.le))
      apply exp_le_exp.mpr
      have scaled := mul_le_mul_of_nonneg_right lengthLower member.1
      linarith)
  calc
    _ ≤ (∫ v in 0..last, exp (-(left / 2) * v) / (upper - v)) := positiveComparison
    _ = (∫ v in 0..mid, exp (-(left / 2) * v) / (upper - v)) +
        (∫ v in mid..last, exp (-(left / 2) * v) / (upper - v)) :=
      (intervalIntegral.integral_add_adjacent_intervals firstHalf secondHalf).symm
    _ ≤ _ := add_le_add (switchedSpacing_chordIntegral_le first (second.trans_lt lastBelow) (by positivity))
      (switchedSpacing_chordIntegral_le second lastBelow (by positivity))

/-- Freeze the positive subtraction at the right edge while its exponential
coordinate stays in the increasing half of `x * (1 - x)`. -/
theorem switchedSpacing_freeze_subtraction {length right width : ℝ}
    (lengthPositive : 0 < length) (rightBound : length ≤ right) (widthNonneg : 0 ≤ width)
    (belowHalf : exp (-width * length / 2) ≤ 1 / 2) :
    exp (-width * right / 2) * (1 - exp (-width * right / 2)) / right ≤
      exp (-width * length / 2) * (1 - exp (-width * length / 2)) / length := by
  have pointOrdering : exp (-width * right / 2) ≤ exp (-width * length / 2) :=
    exp_le_exp.mpr (by nlinarith only [mul_nonneg widthNonneg (sub_nonneg.mpr rightBound)])
  have products : exp (-width * right / 2) * (1 - exp (-width * right / 2)) ≤
      exp (-width * length / 2) * (1 - exp (-width * length / 2)) := by
    have sumBound : exp (-width * right / 2) + exp (-width * length / 2) ≤ 1 := by linarith
    nlinarith only [mul_nonneg (sub_nonneg.mpr pointOrdering) (sub_nonneg.mpr sumBound)]
  have nonnegative : 0 ≤ exp (-width * length / 2) * (1 - exp (-width * length / 2)) :=
    mul_nonneg (exp_pos _).le (sub_nonneg.mpr (belowHalf.trans (by norm_num)))
  exact (div_le_div_of_nonneg_right products (lengthPositive.le.trans rightBound)).trans
    (div_le_div_of_nonneg_left nonnegative lengthPositive rightBound)

#print axioms switchedSpacing_freeze_twoChords
#print axioms switchedSpacing_freeze_subtraction

end UnifiedSievePilot
