import SprintTailQuadratureBounds

namespace UnifiedSievePilot

open Chen.LinearSieve MeasureTheory Polynomial Real Set
open scoped Polynomial

noncomputable section

theorem tailSieveQuadratic_continuous : ContinuousOn tailSieveQuadraticIntegral (Icc 0 (16 / 15)) := by
  have affine : ContinuousOn (fun t : ℝ => 3 + t) (Icc 0 (16 / 15)) :=
    continuousOn_const.add continuousOn_id
  have upper : ContinuousOn (fun t : ℝ => upperLinearSieveFunction (3 + t)) (Icc 0 (16 / 15)) :=
    continuousOn_upperLinearSieveFunction.comp affine (by
      intro t member
      change 1 < (3 : ℝ) + t
      linarith only [member.1])
  have recovered : ContinuousOn
      (fun t : ℝ => (3 + t) * upperLinearSieveFunction (3 + t) / linearSieveInitialConstant - 1)
      (Icc 0 (16 / 15)) :=
    ((affine.mul upper).div_const linearSieveInitialConstant).sub continuousOn_const
  refine recovered.congr ?_
  intro t member
  dsimp only
  rw [tailSieve_upper_three_to_five member.1 (member.2.trans (by norm_num))]
  have denominator : (3 : ℝ) + t ≠ 0 := by linarith only [member.1]
  field_simp [denominator, linearSieveInitialConstant_pos.ne']
  <;> ring

theorem tailQuadratureCubic_lower {width : ℝ} (nonnegative : 0 ≤ width) (upper : width ≤ 16 / 15) :
    aeval width tailQuadratureCubic ≤ tailSieveCubicIntegral width := by
  let poly := tailQuadratureQuadratic * tailReciprocalApprox (8 / 15) (53 / 15) 1
  have actualIntegrable : IntervalIntegrable (fun t => tailSieveQuadraticIntegral t / (3 + t)) volume 0 width := by
    apply ContinuousOn.intervalIntegrable_of_Icc nonnegative
    apply (tailSieveQuadratic_continuous.mono (Icc_subset_Icc_right upper)).div
      (continuousOn_const.add continuousOn_id)
    intro t member
    change (3 : ℝ) + t ≠ 0
    linarith only [member.1]
  change aeval width (tailPolynomialPrimitive poly) ≤ _
  rw [← tailPolynomialPrimitive_integral]
  unfold tailSieveCubicIntegral
  apply intervalIntegral.integral_mono_on nonnegative (poly.continuous_aeval.intervalIntegrable _ _) actualIntegrable
  intro t member
  have quadratic := tailQuadratureQuadratic_enclosure member.1 (member.2.trans upper)
  have inv := tailReciprocalApprox_error (53 / 15) 1 (by norm_num) (by norm_num)
    member.1 (member.2.trans upper)
  dsimp only at inv
  simp only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, one_mul] at inv
  rw [show (53 : ℝ) / 15 + (t - 8 / 15) = 3 + t by ring] at inv
  unfold poly
  rw [map_mul, show tailSieveQuadraticIntegral t / (3 + t) =
    tailSieveQuadraticIntegral t * (1 / (3 + t)) by rw [div_eq_mul_one_div]]
  exact mul_le_mul quadratic.2.1 inv.2.1 inv.1 (quadratic.1.trans quadratic.2.1)

/-- The exact scaled upper-sieve marked integral on the interval where its
degree-two correction is present. -/
def tailSieveMarkedIntegral : ℝ :=
  ∫ t in (0 : ℝ)..(16 / 15),
    (1 + tailSieveQuadraticIntegral (16 / 15 - t)) * (1 / (1 + t)) * (1 / (61 / 15 - t))

set_option maxHeartbeats 1000000 in
theorem tailQuadratureMarked_upper :
    tailSieveMarkedIntegral ≤ aeval (16 / 15 : ℝ) tailQuadratureMarked + 8 / 20000000 := by
  let poly := (1 + tailQuadratureQuadratic.comp (C (16 / 15) - X)) *
    tailReciprocalApprox (8 / 15) (23 / 15) 1 * tailReciprocalApprox (8 / 15) (53 / 15) (-1)
  let actual (t : ℝ) := (1 + tailSieveQuadraticIntegral (16 / 15 - t)) * (1 / (1 + t)) * (1 / (61 / 15 - t))
  have approxIntegrable : IntervalIntegrable (fun t : ℝ => aeval t poly) volume 0 (16 / 15) :=
    poly.continuous_aeval.intervalIntegrable _ _
  have actualIntegrable : IntervalIntegrable actual volume 0 (16 / 15) := by
    apply ContinuousOn.intervalIntegrable_of_Icc (by norm_num)
    apply ContinuousOn.mul
    · apply ContinuousOn.mul
      · apply continuousOn_const.add
        refine tailSieveQuadratic_continuous.comp (continuousOn_const.sub continuousOn_id) ?_
        intro t member
        exact ⟨sub_nonneg.mpr member.2, sub_le_self _ member.1⟩
      · apply continuousOn_const.div (continuousOn_const.add continuousOn_id)
        intro t member
        change (1 : ℝ) + t ≠ 0
        linarith only [member.1]
    · apply continuousOn_const.div (continuousOn_const.sub continuousOn_id)
      intro t member
      change (61 / 15 : ℝ) - t ≠ 0
      linarith only [member.2]
  have compare (t : ℝ) (member : t ∈ Icc 0 (16 / 15)) :
      actual t ≤ aeval t poly + 7 / 20000000 := by
    have quadratic := tailQuadratureQuadratic_enclosure (sub_nonneg.mpr member.2) (sub_le_self _ member.1)
    have first := tailReciprocalApprox_error (23 / 15) 1 (by norm_num) (by norm_num) member.1 member.2
    have second := tailReciprocalApprox_error (53 / 15) (-1) (by norm_num) (by norm_num) member.1 member.2
    dsimp only at first second
    simp only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, one_mul, Rat.cast_neg, neg_one_mul] at first second
    rw [show (23 : ℝ) / 15 + (t - 8 / 15) = 1 + t by ring] at first
    rw [show (53 : ℝ) / 15 + -(t - 8 / 15) = 61 / 15 - t by ring] at second
    let quad := tailSieveQuadraticIntegral (16 / 15 - t)
    let quadApprox := aeval (16 / 15 - t : ℝ) tailQuadratureQuadratic
    let firstInverse := 1 / (1 + t)
    let secondInverse := 1 / ((61 / 15 : ℝ) - t)
    let firstApprox := aeval t (tailReciprocalApprox (8 / 15) (23 / 15) 1)
    let secondApprox := aeval t (tailReciprocalApprox (8 / 15) (53 / 15) (-1))
    have firstNonnegative : 0 ≤ firstInverse := first.1.trans first.2.1
    have secondNonnegative : 0 ≤ secondInverse := second.1.trans second.2.1
    have firstBound : firstInverse ≤ 1 := by
      unfold firstInverse
      apply (div_le_one (by linarith only [member.1])).mpr
      linarith only [member.1]
    have secondBound : secondInverse ≤ 1 := by
      unfold secondInverse
      apply (div_le_one (by linarith only [member.2])).mpr
      linarith only [member.2]
    have firstApproxBound : firstApprox ≤ 1 := first.2.1.trans firstBound
    have quadApproxBound : 1 + quadApprox ≤ 2 := by
      have smaller := quadratic.2.1.trans quadratic.2.2.2
      change quadApprox ≤ 1 at smaller
      linarith only [smaller]
    have quadError : quad - quadApprox ≤ 3 / 20000000 := by
      have result := quadratic.2.2.1
      change quad ≤ quadApprox + 3 / 20000000 at result
      linarith only [result]
    have firstError : firstInverse - firstApprox ≤ 1 / 20000000 := by
      have result := first.2.2
      change firstInverse ≤ firstApprox + 1 / 20000000 at result
      linarith only [result]
    have secondError : secondInverse - secondApprox ≤ 1 / 20000000 := by
      have result := second.2.2
      change secondInverse ≤ secondApprox + 1 / 20000000 at result
      linarith only [result]
    have firstCost := mul_le_mul
      (mul_le_mul quadError firstBound firstNonnegative (by norm_num : (0 : ℝ) ≤ 3 / 20000000))
      secondBound secondNonnegative (by norm_num)
    have secondCost := mul_le_mul
      (mul_le_mul quadApproxBound firstError (sub_nonneg.mpr first.2.1) (by norm_num : (0 : ℝ) ≤ 2))
      secondBound secondNonnegative (by norm_num)
    have thirdCost := mul_le_mul
      (mul_le_mul quadApproxBound firstApproxBound first.1 (by norm_num : (0 : ℝ) ≤ 2))
      secondError (sub_nonneg.mpr second.2.1) (by norm_num)
    unfold poly actual
    simp only [map_mul, map_add, map_one, Polynomial.aeval_comp, map_sub, Polynomial.aeval_C, Polynomial.aeval_X]
    rw [show algebraMap ℚ ℝ (16 / 15) = (16 / 15 : ℝ) by
      change ((16 / 15 : ℚ) : ℝ) = _
      push_cast <;> rfl]
    change (1 + quad) * firstInverse * secondInverse ≤
      (1 + quadApprox) * firstApprox * secondApprox + 7 / 20000000
    nlinarith only [firstCost, secondCost, thirdCost]
  have integrated := intervalIntegral.integral_mono_on (show (0 : ℝ) ≤ 16 / 15 by norm_num) actualIntegrable
    (approxIntegrable.add intervalIntegrable_const) compare
  rw [intervalIntegral.integral_add approxIntegrable intervalIntegrable_const, tailPolynomialPrimitive_integral,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul] at integrated
  change tailSieveMarkedIntegral ≤ aeval (16 / 15 : ℝ) tailQuadratureMarked + (16 / 15) * (7 / 20000000) at integrated
  exact integrated.trans (by linarith)

#print axioms tailQuadratureCubic_lower
#print axioms tailQuadratureMarked_upper

end

end UnifiedSievePilot
