import ChenTheorem.Lemma9.LinearSieve.InitialConstantCalibration
import Mathlib.Tactic

namespace UnifiedSievePilot

open Chen.LinearSieve MeasureTheory Real Set

noncomputable section

/-- The first correction to the calibrated upper sieve function. -/
def tailSieveQuadraticIntegral (width : ℝ) : ℝ :=
  ∫ t in 0..width, log (1 + t) / (2 + t)

/-- The correction in the next lower-sieve interval. -/
def tailSieveCubicIntegral (width : ℝ) : ℝ :=
  ∫ t in 0..width, tailSieveQuadraticIntegral t / (3 + t)

theorem tailSieve_upper_three_to_five {width : ℝ}
    (nonnegative : 0 ≤ width) (upper : width ≤ 2) :
    upperLinearSieveFunction (3 + width) =
      linearSieveInitialConstant * (1 + tailSieveQuadraticIntegral width) / (3 + width) := by
  let upperPrimitive (t : ℝ) := (3 + t) * upperLinearSieveFunction (3 + t)
  let lowerDensity (t : ℝ) := linearSieveInitialConstant * (log (1 + t) / (2 + t))
  have continuousPrimitive : ContinuousOn upperPrimitive (Icc 0 width) := by
    apply (continuousOn_const.add continuousOn_id).mul
    exact continuousOn_upperLinearSieveFunction.comp (continuousOn_const.add continuousOn_id) (by
      intro t member
      change 1 < (3 : ℝ) + t
      linarith only [member.1])
  have continuousDensity : ContinuousOn lowerDensity (Icc 0 width) := by
    apply continuousOn_const.mul
    refine ((continuousOn_const.add continuousOn_id).log ?_).div
      (continuousOn_const.add continuousOn_id) ?_
    · intro t member
      change (1 : ℝ) + t ≠ 0
      linarith only [member.1]
    · intro t member
      change (2 : ℝ) + t ≠ 0
      linarith only [member.1]
  have derivative (t : ℝ) (member : t ∈ Ioo 0 width) : HasDerivAt upperPrimitive (lowerDensity t) t := by
    have atPoint := hasDerivAt_mul_upperLinearSieveFunction (3 + t) (by linarith only [member.1])
    have affine : HasDerivAt (fun x : ℝ => 3 + x) 1 t := (hasDerivAt_id t).const_add 3
    have lower := lowerLinearSieveFunction_initial (3 + t - 1)
      (by linarith only [member.1]) (by linarith only [member.2, upper])
    rw [show (3 : ℝ) + t - 1 = 2 + t by ring, show (2 : ℝ) + t - 1 = 1 + t by ring] at lower
    have physical : HasDerivAt upperPrimitive (lowerLinearSieveFunction (3 + t - 1) * 1) t :=
      atPoint.comp t affine
    have derivativeValue : lowerLinearSieveFunction (3 + t - 1) * 1 = lowerDensity t := by
      rw [mul_one, show (3 : ℝ) + t - 1 = 2 + t by ring, lower]
      unfold lowerDensity
      ring
    rwa [derivativeValue] at physical
  have integral := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le nonnegative continuousPrimitive derivative
    (continuousDensity.intervalIntegrable_of_Icc nonnegative)
  have atZero : upperPrimitive 0 = linearSieveInitialConstant := by
    unfold upperPrimitive
    rw [add_zero, upperLinearSieveFunction_initial 3 (by norm_num) (by norm_num)]
    ring
  change (∫ t in 0..width, linearSieveInitialConstant * (log (1 + t) / (2 + t))) =
    (3 + width) * upperLinearSieveFunction (3 + width) - upperPrimitive 0 at integral
  rw [intervalIntegral.integral_const_mul, ← tailSieveQuadraticIntegral, atZero] at integral
  apply (eq_div_iff (show (3 : ℝ) + width ≠ 0 by linarith)).mpr
  nlinarith only [integral]

theorem tailSieve_lower_four_to_six {width : ℝ}
    (nonnegative : 0 ≤ width) (upper : width ≤ 2) :
    lowerLinearSieveFunction (4 + width) =
      linearSieveInitialConstant * (log (3 + width) + tailSieveCubicIntegral width) / (4 + width) := by
  let lowerPrimitive (t : ℝ) :=
    (4 + t) * lowerLinearSieveFunction (4 + t) - linearSieveInitialConstant * log (3 + t)
  let correction (t : ℝ) := linearSieveInitialConstant * (tailSieveQuadraticIntegral t / (3 + t))
  have continuousPrimitive : ContinuousOn lowerPrimitive (Icc 0 width) := by
    apply ContinuousOn.sub
    · apply (continuousOn_const.add continuousOn_id).mul
      exact continuousOn_lowerLinearSieveFunction.comp (continuousOn_const.add continuousOn_id) (by
        intro t member
        change 2 ≤ (4 : ℝ) + t
        linarith only [member.1])
    · apply continuousOn_const.mul
      apply (continuousOn_const.add continuousOn_id).log
      intro t member
      change (3 : ℝ) + t ≠ 0
      linarith only [member.1]
  have correctionEqual (t : ℝ) (member : t ∈ Icc 0 width) :
      correction t = upperLinearSieveFunction (3 + t) - linearSieveInitialConstant / (3 + t) := by
    unfold correction
    rw [tailSieve_upper_three_to_five member.1 (member.2.trans upper)]
    ring
  have continuousCorrection : ContinuousOn correction (Icc 0 width) := by
    apply ContinuousOn.congr _ correctionEqual
    apply ContinuousOn.sub
    · exact continuousOn_upperLinearSieveFunction.comp (continuousOn_const.add continuousOn_id) (by
        intro t member
        change 1 < (3 : ℝ) + t
        linarith only [member.1])
    · apply continuousOn_const.div (continuousOn_const.add continuousOn_id)
      intro t member
      change (3 : ℝ) + t ≠ 0
      linarith only [member.1]
  have derivative (t : ℝ) (member : t ∈ Ioo 0 width) : HasDerivAt lowerPrimitive (correction t) t := by
    have lowerAt := hasDerivAt_mul_lowerLinearSieveFunction (4 + t) (by linarith only [member.1])
    have lowerAffine : HasDerivAt (fun x : ℝ => 4 + x) 1 t := (hasDerivAt_id t).const_add 4
    have logAffine : HasDerivAt (fun x : ℝ => 3 + x) 1 t := (hasDerivAt_id t).const_add 3
    have logAt := (logAffine.log (by linarith only [member.1])).const_mul linearSieveInitialConstant
    have all := (lowerAt.comp t lowerAffine).sub logAt
    rw [correctionEqual t ⟨member.1.le, member.2.le⟩]
    convert all using 1 <;> first | rfl | simp [show (4 : ℝ) + t - 1 = 3 + t by ring, div_eq_mul_inv]
  have integral := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le nonnegative continuousPrimitive derivative
    (continuousCorrection.intervalIntegrable_of_Icc nonnegative)
  have atZero : lowerPrimitive 0 = 0 := by
    unfold lowerPrimitive
    rw [add_zero, add_zero, lowerLinearSieveFunction_initial 4 (by norm_num) (by norm_num)]
    norm_num
    ring
  change (∫ t in 0..width, linearSieveInitialConstant * (tailSieveQuadraticIntegral t / (3 + t))) =
    ((4 + width) * lowerLinearSieveFunction (4 + width) - linearSieveInitialConstant * log (3 + width)) -
      lowerPrimitive 0 at integral
  rw [intervalIntegral.integral_const_mul, ← tailSieveCubicIntegral, atZero, sub_zero] at integral
  apply (eq_div_iff (show (4 : ℝ) + width ≠ 0 by linarith)).mpr
  nlinarith only [integral]

#print axioms tailSieve_upper_three_to_five
#print axioms tailSieve_lower_four_to_six

end

end UnifiedSievePilot
