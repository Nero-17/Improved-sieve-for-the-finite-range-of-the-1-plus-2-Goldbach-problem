import SprintTailQuadratureReciprocal
import SprintTailLinearSieveFormulas

namespace UnifiedSievePilot

open Chen.LinearSieve MeasureTheory Polynomial Real Set
open scoped Polynomial

noncomputable section

private theorem tailIntegral_enclosure {approximation actual : ℝ → ℝ} {width error : ℝ}
    (nonnegative : 0 ≤ width)
    (approxIntegrable : IntervalIntegrable approximation volume 0 width)
    (actualIntegrable : IntervalIntegrable actual volume 0 width)
    (lower : ∀ t ∈ Icc 0 width, approximation t ≤ actual t)
    (upper : ∀ t ∈ Icc 0 width, actual t ≤ approximation t + error) :
    (∫ t in 0..width, approximation t) ≤ (∫ t in 0..width, actual t) ∧
      (∫ t in 0..width, actual t) ≤ (∫ t in 0..width, approximation t) + width * error := by
  refine ⟨intervalIntegral.integral_mono_on nonnegative approxIntegrable actualIntegrable lower, ?_⟩
  have upperIntegral := intervalIntegral.integral_mono_on nonnegative actualIntegrable
    (approxIntegrable.add intervalIntegrable_const) upper
  simpa only [intervalIntegral.integral_add approxIntegrable intervalIntegrable_const,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul] using upperIntegral

set_option maxHeartbeats 800000 in
private theorem tailQuadratureLog_enclosure {width : ℝ} (nonnegative : 0 ≤ width) (upper : width ≤ 16 / 15) :
    0 ≤ aeval width tailQuadratureLog ∧
      aeval width tailQuadratureLog ≤ log (1 + width) ∧
      log (1 + width) ≤ aeval width tailQuadratureLog + 1 / 10000000 := by
  let approximation (t : ℝ) := aeval t (tailReciprocalApprox (8 / 15) (23 / 15) 1)
  have bound (t : ℝ) (member : t ∈ Icc 0 width) :
      0 ≤ approximation t ∧ approximation t ≤ 1 / (1 + t) ∧
        1 / (1 + t) ≤ approximation t + 1 / 20000000 := by
    have estimate := tailReciprocalApprox_error (23 / 15) 1 (by norm_num) (by norm_num)
      member.1 (member.2.trans upper)
    dsimp only at estimate
    simp only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, one_mul] at estimate
    rw [show (23 : ℝ) / 15 + (t - 8 / 15) = 1 + t by ring] at estimate
    exact estimate
  have approxIntegrable : IntervalIntegrable approximation volume 0 width :=
    (tailReciprocalApprox (8 / 15) (23 / 15) 1).continuous_aeval.intervalIntegrable _ _
  have denominator (t : ℝ) (member : t ∈ uIcc 0 width) : (1 : ℝ) + t ≠ 0 := by
    rw [uIcc_of_le nonnegative] at member
    linarith only [member.1]
  have actualIntegrable : IntervalIntegrable (fun t : ℝ => 1 / (1 + t)) volume 0 width :=
    (continuousOn_const.div (continuous_const.add continuous_id).continuousOn denominator).intervalIntegrable
  have actualIntegral : (∫ t in 0..width, 1 / (1 + t)) = log (1 + width) := by
    have derivative (t : ℝ) (member : t ∈ uIcc 0 width) :
        HasDerivAt (fun x : ℝ => log (1 + x)) (1 / (1 + t)) t := by
      simpa only [id_eq, add_comm] using
        (((hasDerivAt_id' t).const_add (1 : ℝ)).log (by simpa only [add_comm] using denominator t member))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt derivative actualIntegrable]
    simp
  have approxIntegral : (∫ t in 0..width, approximation t) = aeval width tailQuadratureLog :=
    tailPolynomialPrimitive_integral _ _
  have nonnegativeApprox := intervalIntegral.integral_nonneg (μ := volume) nonnegative (fun t member => (bound t member).1)
  have error := tailIntegral_enclosure nonnegative approxIntegrable actualIntegrable
    (fun t member => (bound t member).2.1) (fun t member => (bound t member).2.2)
  change 0 ≤ (∫ t in 0..width, approximation t) at nonnegativeApprox
  rw [approxIntegral] at nonnegativeApprox
  rw [approxIntegral, actualIntegral] at error
  exact ⟨nonnegativeApprox, error.1, error.2.trans (by linarith only [upper])⟩

set_option maxHeartbeats 1000000 in
theorem tailQuadratureQuadratic_enclosure {width : ℝ} (nonnegative : 0 ≤ width) (upper : width ≤ 16 / 15) :
    0 ≤ aeval width tailQuadratureQuadratic ∧
      aeval width tailQuadratureQuadratic ≤ tailSieveQuadraticIntegral width ∧
      tailSieveQuadraticIntegral width ≤ aeval width tailQuadratureQuadratic + 3 / 20000000 ∧
      tailSieveQuadraticIntegral width ≤ 1 := by
  let approx (t : ℝ) := aeval t (tailQuadratureLog * tailReciprocalApprox (8 / 15) (38 / 15) 1)
  let actual (t : ℝ) := log (1 + t) / (2 + t)
  have approxIntegrable : IntervalIntegrable approx volume 0 width :=
    (tailQuadratureLog * tailReciprocalApprox (8 / 15) (38 / 15) 1).continuous_aeval.intervalIntegrable _ _
  have actualIntegrable : IntervalIntegrable actual volume 0 width := by
    apply ContinuousOn.intervalIntegrable_of_Icc nonnegative
    refine ((continuousOn_const.add continuousOn_id).log ?_).div (continuousOn_const.add continuousOn_id) ?_
    · intro t member
      change (1 : ℝ) + t ≠ 0
      linarith only [member.1]
    · intro t member
      change (2 : ℝ) + t ≠ 0
      linarith only [member.1]
  have estimates (t : ℝ) (member : t ∈ Icc 0 width) :
      0 ≤ approx t ∧ approx t ≤ actual t ∧
        actual t ≤ approx t + 7 / 60000000 ∧ actual t ≤ 8 / 15 := by
    obtain ⟨logApproxNonnegative, logApproxLower, logApproxUpper⟩ :=
      tailQuadratureLog_enclosure member.1 (member.2.trans upper)
    have inverse := tailReciprocalApprox_error (38 / 15) 1 (by norm_num) (by norm_num)
      member.1 (member.2.trans upper)
    dsimp only at inverse
    simp only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, one_mul] at inverse
    rw [show (38 : ℝ) / 15 + (t - 8 / 15) = 2 + t by ring] at inverse
    obtain ⟨invApproxNonnegative, invApproxLower, invApproxUpper⟩ := inverse
    have inverseUpper : 1 / (2 + t) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith only [member.1])
    have logUpper : log (1 + t) ≤ 16 / 15 := by
      have elementary := log_le_sub_one_of_pos (show (0 : ℝ) < 1 + t by linarith only [member.1])
      linarith only [elementary, member.2, upper]
    have logNonnegative := logApproxNonnegative.trans logApproxLower
    have inverseNonnegative := invApproxNonnegative.trans invApproxLower
    unfold approx actual
    rw [map_mul, show log (1 + t) / (2 + t) = log (1 + t) * (1 / (2 + t)) by rw [div_eq_mul_one_div]]
    refine ⟨mul_nonneg logApproxNonnegative invApproxNonnegative,
      mul_le_mul logApproxLower invApproxLower invApproxNonnegative logNonnegative, ?_, ?_⟩
    · have logError : log (1 + t) - aeval t tailQuadratureLog ≤ 1 / 10000000 := by
        linarith only [logApproxUpper]
      have invError : 1 / (2 + t) - aeval t (tailReciprocalApprox (8 / 15) (38 / 15) 1) ≤
          1 / 20000000 := by linarith only [invApproxUpper]
      have first := mul_le_mul logError inverseUpper
        inverseNonnegative (by norm_num : (0 : ℝ) ≤ 1 / 10000000)
      have second := mul_le_mul (logApproxLower.trans logUpper) invError
        (sub_nonneg.mpr invApproxLower) (by norm_num : (0 : ℝ) ≤ 16 / 15)
      nlinarith only [first, second]
    · exact (mul_le_mul logUpper inverseUpper inverseNonnegative (by norm_num)).trans_eq (by norm_num)
  have approxIntegral : (∫ t in 0..width, approx t) = aeval width tailQuadratureQuadratic :=
    tailPolynomialPrimitive_integral _ _
  have error := tailIntegral_enclosure nonnegative approxIntegrable actualIntegrable
    (fun t member => (estimates t member).2.1) (fun t member => (estimates t member).2.2.1)
  have nonnegativeApprox := intervalIntegral.integral_nonneg (μ := volume) nonnegative (fun t member => (estimates t member).1)
  have actualUpper := intervalIntegral.integral_mono_on nonnegative actualIntegrable intervalIntegrable_const
    (fun t member => (estimates t member).2.2.2)
  rw [approxIntegral] at error nonnegativeApprox
  have actualEq : (∫ t in 0..width, actual t) = tailSieveQuadraticIntegral width := rfl
  rw [actualEq] at error actualUpper
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at actualUpper
  exact ⟨nonnegativeApprox, error.1, error.2.trans (by linarith only [upper]), actualUpper.trans (by linarith only [upper])⟩

end

end UnifiedSievePilot
