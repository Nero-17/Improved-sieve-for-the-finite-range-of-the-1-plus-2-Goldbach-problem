import SprintCentralAbelFiniteTheta
import SprintCentralAbelWideSuffix
import ChenSections.SectionFour.Directed

namespace UnifiedSievePilot

open ChenSections ChenSections.MiddleRevised ChenSections.SectionFour
  ChenSections.LowerRowProof Filter MeasureTheory Real Set
open scoped Topology

noncomputable section

private def centralNegativeThetaPrimitive (x : ℝ) : ℝ :=
  (0.19 * 1.86) / (sqrt x * log x)

private theorem centralNegativeThetaPrimitive_hasDerivAt {x : ℝ} (large : 1 < x) :
    HasDerivAt centralNegativeThetaPrimitive
      (-((0.19 * 1.86) * (log x + 2) / (2 * x * sqrt x * log x ^ 2))) x := by
  have positive := zero_lt_one.trans large
  have logPositive := log_pos large
  have rootPositive := sqrt_pos.mpr positive
  have denominator := (Real.hasDerivAt_sqrt positive.ne').mul (Real.hasDerivAt_log positive.ne')
  have derivative := (hasDerivAt_const x (0.19 * 1.86 : ℝ)).div denominator
    (mul_ne_zero rootPositive.ne' logPositive.ne')
  have inverseRoot : sqrt x * x⁻¹ = (sqrt x)⁻¹ := by
    field_simp [positive.ne', rootPositive.ne']
    nlinarith only [sq_sqrt positive.le]
  have factor : 1 / (2 * sqrt x) * log x + sqrt x * x⁻¹ =
      (log x + 2) / (2 * sqrt x) := by
    rw [inverseRoot]
    field_simp [rootPositive.ne']
    <;> ring
  change HasDerivAt centralNegativeThetaPrimitive
    ((0 * (sqrt x * log x) - (0.19 * 1.86) * (1 / (2 * sqrt x) * log x + sqrt x * x⁻¹)) /
      (sqrt x * log x)^2) x at derivative
  convert derivative using 1
  simp only [zero_mul, zero_sub, factor, mul_pow, sq_sqrt positive.le]
  field_simp [positive.ne', logPositive.ne', rootPositive.ne']
  <;> ring

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem centralAbel_log592900_lower : 13.29 ≤ log (592900 : ℝ) := by
  let enclosure := Directed.roundAt (Directed.logRational (592900 : ℚ)) 12
  have bound := ((Rat.cast_le (K := ℝ)).mpr
    (show (13.29 : ℚ) ≤ enclosure.lo by decide +kernel)).trans
    (enclosure.sound (by decide +kernel)).1
  norm_num at bound ⊢
  exact bound

private theorem centralAbel_finiteIntegrand_le {x : ℝ} (lower : 592900 ≤ x) (upper : x ≤ 10^9) :
    -reciprocalKernelDerivative x * (Chebyshev.theta x - x) ≤
      -((0.19 * 1.86) * (log x + 2) / (2 * x * sqrt x * log x ^ 2)) := by
  have large : 1 < x := (by norm_num : (1 : ℝ) < 592900).trans_le lower
  have positive := zero_lt_one.trans large
  have rootPositive := sqrt_pos.mpr positive
  have logPositive := log_pos large
  have logLower := centralAbel_log592900_lower.trans (log_le_log (by norm_num) lower)
  have derivativeNonneg : 0 ≤ -reciprocalKernelDerivative x := by
    unfold reciprocalKernelDerivative
    rw [neg_div, neg_neg]
    positivity
  have compared := mul_le_mul_of_nonneg_left (centralAbel_finite_theta lower upper).2 derivativeNonneg
  have exactProduct :
      -reciprocalKernelDerivative x * -(0.19 * sqrt x) =
        -(0.19 * (log x + 1) / (x * sqrt x * log x ^ 2)) := by
    unfold reciprocalKernelDerivative
    rw [neg_div, neg_neg]
    field_simp [positive.ne', logPositive.ne', rootPositive.ne'] <;>
      nlinarith only [sq_sqrt positive.le,
      congrArg (fun y : ℝ => y * log x) (sq_sqrt positive.le)]
  refine compared.trans (exactProduct.le.trans ?_)
  apply neg_le_neg
  rw [show 2 * x * sqrt x * log x ^ 2 = 2 * (x * sqrt x * log x ^ 2) by ring,
    ← div_div]
  exact div_le_div_of_nonneg_right (by norm_num; linarith only [logLower]) (by positivity)

private theorem centralAbel_finiteIntegral_le {left : ℝ} (lower : 592900 ≤ left) (upper : left ≤ 10^9) :
    (∫ x in left..(10 : ℝ)^9, -reciprocalKernelDerivative x * (Chebyshev.theta x - x)) ≤
      centralNegativeThetaPrimitive (10^9) - centralNegativeThetaPrimitive left := by
  have large : 1 < left := (by norm_num : (1 : ℝ) < 592900).trans_le lower
  let derivative (x : ℝ) := -((0.19 * 1.86) * (log x + 2) / (2 * x * sqrt x * log x ^ 2))
  have continuous : ContinuousOn derivative (Icc left ((10 : ℝ)^9)) := by
    intro x member
    have xLarge := large.trans_le member.1
    have xPositive := zero_lt_one.trans xLarge
    have logPositive := log_pos xLarge
    apply ContinuousAt.continuousWithinAt
    unfold derivative
    fun_prop (disch := positivity)
  have derivativeIntegrable := continuous.intervalIntegrable_of_Icc upper (μ := volume)
  have kernelContinuous : ContinuousOn (fun x => -reciprocalKernelDerivative x)
      (uIcc left ((10 : ℝ)^9)) := by
    rw [uIcc_of_le upper]
    exact (reciprocalKernelDerivative_continuousOn large).neg
  have thetaIntegrable := Chebyshev.theta_mono.intervalIntegrable
    (μ := volume) (a := left) (b := (10 : ℝ)^9)
  have selfIntegrable := continuous_id.intervalIntegrable (μ := volume) left ((10 : ℝ)^9)
  have differenceIntegrable := (thetaIntegrable.sub selfIntegrable).continuousOn_mul kernelContinuous
  have integral : (∫ x in left..(10 : ℝ)^9, derivative x) =
      centralNegativeThetaPrimitive (10^9) - centralNegativeThetaPrimitive left := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le upper
    · intro x member
      exact (centralNegativeThetaPrimitive_hasDerivAt (large.trans_le member.1)).continuousAt.continuousWithinAt
    · intro x member
      exact centralNegativeThetaPrimitive_hasDerivAt (large.trans member.1)
    · exact derivativeIntegrable
  rw [← integral]
  exact intervalIntegral.integral_mono_on upper differenceIntegrable derivativeIntegrable
    (fun _ member => centralAbel_finiteIntegrand_le (lower.trans member.1) member.2)

private theorem centralAbel_finiteBoundary_le {left : ℝ} (lower : 592900 ≤ left) (upper : left ≤ 10^9) :
    -(reciprocalKernel left * (Chebyshev.theta left - left)) ≤ 2.002 / (sqrt left * log left) := by
  have large : 1 < left := (by norm_num : (1 : ℝ) < 592900).trans_le lower
  have positive := zero_lt_one.trans large
  have logPositive := log_pos large
  have rootPositive := sqrt_pos.mpr positive
  have nonnegative : 0 ≤ reciprocalKernel left := by unfold reciprocalKernel; positivity
  have compared := mul_le_mul_of_nonneg_left (centralAbel_finite_theta lower upper).1 nonnegative
  calc
    _ = reciprocalKernel left * (left - Chebyshev.theta left) := by ring
    _ ≤ reciprocalKernel left * (2.002 * sqrt left) := compared
    _ = _ := by
      unfold reciprocalKernel
      field_simp [positive.ne', logPositive.ne', rootPositive.ne']
      nlinarith only [sq_sqrt positive.le]

private theorem centralAbel_continuationFee_le {left : ℝ} (lower : 592900 ≤ left) :
    (2.002 - 0.19 * 1.86) / (sqrt left * log left) +
      centralNegativeThetaPrimitive (10^9) +
      (2 * log ((10 : ℝ)^9) + 6) / (8 * π * sqrt ((10 : ℝ)^9)) ≤ 0.000222 := by
  have leftRoot : 770 ≤ sqrt left := (le_sqrt (by norm_num) (by linarith only [lower])).2
    (by norm_num; exact lower)
  have leftLog := centralAbel_log592900_lower.trans (log_le_log (by norm_num) lower)
  have atLeft : (2.002 - 0.19 * 1.86) / (sqrt left * log left) ≤
      (2.002 - 0.19 * 1.86) / (770 * 13.29) := by
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num)
      (mul_le_mul leftRoot leftLog (by norm_num) (sqrt_nonneg left))
  have rightRoot : (31622 : ℝ) ≤ sqrt ((10 : ℝ)^9) :=
    (le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
  have rightLog : (20 : ℝ) ≤ log ((10 : ℝ)^9) ∧ log ((10 : ℝ)^9) ≤ 20.727 := by
    rw [log_pow]
    norm_num
    exact ⟨by linarith only [switchedPilot_longLogTen.1], by linarith only [switchedPilot_longLogTen.2]⟩
  have atRight : centralNegativeThetaPrimitive (10^9) ≤ (0.19 * 1.86) / (31622 * 20) := by
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num)
      (mul_le_mul rightRoot rightLog.1 (by norm_num) (by positivity))
  have piLower : (3.141 : ℝ) ≤ π := by linarith only [pi_gt_d4]
  have tail : (2 * log ((10 : ℝ)^9) + 6) / (8 * π * sqrt ((10 : ℝ)^9)) ≤
      (2 * 20.727 + 6) / (8 * 3.141 * 31622) := by
    have numerator : 2 * log ((10 : ℝ)^9) + 6 ≤ 2 * 20.727 + 6 := by linarith only [rightLog.2]
    exact (div_le_div_of_nonneg_right numerator
      (by positivity : 0 ≤ 8 * π * sqrt ((10 : ℝ)^9))).trans
      (div_le_div_of_nonneg_left (by norm_num) (by norm_num)
        (mul_le_mul (mul_le_mul_of_nonneg_left piLower (by norm_num)) rightRoot (by norm_num) (by positivity)))
  linarith only [atLeft, atRight, tail]

/-- The sizeable negative finite θ integral bridges the interval above the
finite reciprocal certificate to the sharp high-range asymptotic. -/
theorem centralAbel_harmonic_continuation_le [GeneralizedRiemannHypothesis] {left right : ℝ}
    (lower : 592900 ≤ left) (leftOrder : left ≤ 10^9) (rightOrder : 10^9 ≤ right) :
    reciprocalPrimeMass left right ≤ log (log right) - log (log left) + 0.000222 := by
  have leftLarge : 1 < left := (by norm_num : (1 : ℝ) < 592900).trans_le lower
  have middleLarge : (1 : ℝ) < 10^9 := by norm_num
  have rightLarge := middleLarge.trans_le rightOrder
  have leftFee := centralAbel_finiteBoundary_le lower leftOrder
  have leftIntegral := centralAbel_finiteIntegral_le lower leftOrder
  have highIntegral := reciprocalDefect_integral_le_schoenfeld middleLarge rightOrder
    (fun _ member => (abs_le.mp (centralAbel_theta_schoenfeld member.1)).2)
  have rightKernel : 0 ≤ reciprocalKernel right := by unfold reciprocalKernel; positivity [log_pos rightLarge]
  have rightFee := mul_le_mul_of_nonneg_left (abs_le.mp (centralAbel_theta_schoenfeld rightOrder)).2 rightKernel
  have rightFeeValue : reciprocalKernel right * (sqrt right * log right ^ 2 / (8 * π)) =
      log right / (8 * π * sqrt right) := by
    have positive := zero_lt_one.trans rightLarge
    unfold reciprocalKernel
    field_simp [positive.ne', (log_pos rightLarge).ne', pi_pos.ne', (sqrt_pos.mpr positive).ne']
    nlinarith only [sq_sqrt positive.le]
  rw [rightFeeValue] at rightFee
  have rightTailNonneg : 0 ≤ (log right + 6) / (8 * π * sqrt right) := by positivity [log_pos rightLarge]
  have integrable {first last : ℝ} (firstLarge : 1 < first) (order : first ≤ last) :
      IntervalIntegrable (fun x => -reciprocalKernelDerivative x * (Chebyshev.theta x - x))
        volume first last := by
    have continuous : ContinuousOn (fun x => -reciprocalKernelDerivative x) (uIcc first last) := by
      rw [uIcc_of_le order]
      exact (reciprocalKernelDerivative_continuousOn firstLarge).neg
    have theta := Chebyshev.theta_mono.intervalIntegrable (μ := volume) (a := first) (b := last)
    have self := continuous_id.intervalIntegrable (μ := volume) first last
    exact (theta.sub self).continuousOn_mul continuous
  have split := intervalIntegral.integral_add_adjacent_intervals
    (integrable leftLarge leftOrder) (integrable middleLarge rightOrder)
  have combineLeft :
      2.002 / (sqrt left * log left) - centralNegativeThetaPrimitive left =
        (2.002 - 0.19 * 1.86) / (sqrt left * log left) := by
    unfold centralNegativeThetaPrimitive
    ring
  have combineRight :
      log right / (8 * π * sqrt right) +
        ((2 * log ((10 : ℝ)^9) + 6) / sqrt ((10 : ℝ)^9) - (2 * log right + 6) / sqrt right) / (8 * π) =
      (2 * log ((10 : ℝ)^9) + 6) / (8 * π * sqrt ((10 : ℝ)^9)) -
        (log right + 6) / (8 * π * sqrt right) := by
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  have signed := reciprocalPrimeMass_signed_defect leftLarge (leftOrder.trans rightOrder)
  rw [← split] at signed
  have priced : reciprocalPrimeMass left right ≤ log (log right) - log (log left) +
      (2.002 / (sqrt left * log left) - centralNegativeThetaPrimitive left +
        centralNegativeThetaPrimitive (10^9)) +
      (log right / (8 * π * sqrt right) +
        ((2 * log ((10 : ℝ)^9) + 6) / sqrt ((10 : ℝ)^9) - (2 * log right + 6) / sqrt right) / (8 * π)) := by
    rw [sub_eq_iff_eq_add.mp signed]
    have combined := add_le_add_left
      (add_le_add (add_le_add rightFee leftFee) (add_le_add leftIntegral highIntegral))
      (log (log right) - log (log left))
    convert combined using 1 <;> ring
  rw [combineLeft, combineRight] at priced
  have fee := centralAbel_continuationFee_le lower
  linarith only [priced, fee, rightTailNonneg]

theorem centralHarmonicPrefix_continuation_defect_ge [GeneralizedRiemannHypothesis] {left : ℝ}
    (lower : 592900 ≤ left) (upper : left ≤ 10^9) :
    -(0.000222 : ℝ) ≤ centralHarmonicPrefix left - log (log left) - meisselMertensConstant := by
  have tends := (tendsto_const_nhds (x := centralHarmonicPrefix left - log (log left))).sub
    centralHarmonicPrefix_tendsto
  apply ge_of_tendsto tends
  filter_upwards [eventually_ge_atTop (10^9 : ℕ)] with n bound
  have realBelow : (10 : ℝ)^9 ≤ n := by exact_mod_cast bound
  have rightOrder : (10 : ℝ)^9 ≤ (n : ℝ) + 1 / 2 := by linarith only [realBelow]
  have order := upper.trans rightOrder
  have compared := centralAbel_harmonic_continuation_le lower upper rightOrder
  simp only [centralHarmonicPrefix_add_mass order]
  linarith only [compared]

#print axioms centralAbel_harmonic_continuation_le
#print axioms centralHarmonicPrefix_continuation_defect_ge

end
end UnifiedSievePilot
