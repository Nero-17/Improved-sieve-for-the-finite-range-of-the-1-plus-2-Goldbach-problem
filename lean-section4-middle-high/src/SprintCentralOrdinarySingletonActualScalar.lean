import SprintCentralOrdinaryEarlyPrimeCount
import SprintCentralOrdinaryLateEnvelope
import SprintTailDistributionMarkedFive
import Batteries.Tactic.OpenPrivate

namespace UnifiedSievePilot

open Real Finset ChenSections
open scoped Classical BigOperators

noncomputable section

open private CentralLateAPExpression.a CentralLateAPExpression.c CentralLateAPExpression.t
  CentralLateAPExpression.markedWidth CentralLateAPExpression.primeCount from SprintCentralOrdinaryLateEnvelope

def centralSingletonEffective : ℝ := (19 / 40) / 0.998529

def centralSingletonWidth (length : ℝ) : ℝ := (centralSingletonEffective - 21 / 80) * length / 3

def centralSingletonPrimeCoefficient (width : ℝ) : ℝ := (1 + 1.5 / width) / width

theorem centralSingleton_width_bounds {length : ℝ} (lower : 108 ≤ length) :
    7 ≤ centralSingletonWidth length ∧ centralSingletonWidth length ≤ length / 14 := by
  unfold centralSingletonWidth centralSingletonEffective
  constructor <;> linarith only [lower]

theorem centralSingleton_exp_ge500 {width : ℝ} (large : 7 ≤ width) :
    500 ≤ exp width := by
  have series := sum_le_exp_of_nonneg (x := (7 : ℝ)) (by norm_num) 8
  norm_num [sum_range_succ, Nat.factorial] at series
  exact (show (500 : ℝ) ≤ exp 7 by linarith only [series]).trans (exp_le_exp.mpr large)

theorem centralSingleton_primeCoeff_positive {v : ℝ} (positive : 0 < v) :
    0 < centralSingletonPrimeCoefficient v := by unfold centralSingletonPrimeCoefficient; positivity

theorem centralSingleton_prime_prefix_linear [GeneralizedRiemannHypothesis] {x width : ℝ}
    (widthPositive : 0 < width) (xLarge : 500 ≤ x) (logLower : width ≤ log x) :
    tailDistributionPrimeCount x ≤ centralSingletonPrimeCoefficient width * x := by
  have xNonnegative : 0 ≤ x := by linarith only [xLarge]
  have logPositive : 0 < log x := widthPositive.trans_le logLower
  have coefficient : centralSingletonPrimeCoefficient (log x) ≤ centralSingletonPrimeCoefficient width := by
    unfold centralSingletonPrimeCoefficient
    have decreased := div_le_div_of_nonneg_left (show (0 : ℝ) ≤ 1.5 by norm_num) widthPositive logLower
    exact (div_le_div_of_nonneg_right (add_le_add_right decreased 1) logPositive.le).trans
      (div_le_div_of_nonneg_left (by positivity) widthPositive logLower)
  unfold tailDistributionPrimeCount
  refine (centralOrdinary_primeCount_from500 xLarge).trans ?_
  calc
    _ = centralSingletonPrimeCoefficient (log x) * x := by unfold centralSingletonPrimeCoefficient; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right coefficient xNonnegative

theorem centralSingleton_primeCoeff_compare {length : ℝ} (lower : 108 ≤ length) :
    centralSingletonPrimeCoefficient ((3 / 32) * length) ≤
      1.5 * centralSingletonPrimeCoefficient ((21 / 80) * length / 2) := by
  have lengthPositive : 0 < length := by linarith only [lower]
  unfold centralSingletonPrimeCoefficient
  field_simp [lengthPositive.ne']
  nlinarith only [lower, mul_nonneg (sub_nonneg.mpr lower) lengthPositive.le]

private theorem centralSingleton_evalMul (length : ℝ) (a b : CentralLateAPExpression) :
    (a * b).evaluate length = a.evaluate length * b.evaluate length := rfl

private theorem centralSingleton_evalAdd (length : ℝ) (a b : CentralLateAPExpression) :
    (a + b).evaluate length = a.evaluate length + b.evaluate length := rfl

private theorem centralSingleton_evalSub (length : ℝ) (a b : CentralLateAPExpression) :
    (a - b).evaluate length = a.evaluate length - b.evaluate length := rfl

private theorem centralSingleton_evalDiv (length : ℝ) (a b : CentralLateAPExpression) :
    (a / b).evaluate length = a.evaluate length / b.evaluate length := rfl

private theorem centralSingleton_evalNeg (length : ℝ) (a : CentralLateAPExpression) :
    (-a).evaluate length = -a.evaluate length := rfl

/-- Evaluate the certificate's singleton expression at its actual scale. -/
theorem centralSingleton_expression (length : ℝ) :
    CentralLateAPExpression.singletonCost.evaluate length =
      1.5 * exp (-centralSingletonWidth length) * centralSingletonPrimeCoefficient (centralSingletonWidth length) *
        (centralSingletonPrimeCoefficient (centralSingletonWidth length) + exp (-centralSingletonWidth length)) *
        (exp (-((21 / 80) * length / 6)) + centralSingletonPrimeCoefficient ((21 / 80) * length / 2)) := by
  simp only [CentralLateAPExpression.singletonCost, CentralLateAPExpression.evaluate,
    centralSingletonWidth, centralSingletonEffective, centralSingletonPrimeCoefficient,
    centralSingleton_evalMul, centralSingleton_evalAdd, centralSingleton_evalSub, centralSingleton_evalDiv,
    centralSingleton_evalNeg, CentralLateAPExpression.a, CentralLateAPExpression.c,
    CentralLateAPExpression.t, CentralLateAPExpression.markedWidth, CentralLateAPExpression.primeCount]
  norm_num <;> ring_nf <;> simp

set_option maxHeartbeats 1000000 in
/-- The complete crude root singleton count fits the unused marked scalar
allowance. -/
theorem centralSingleton_root_scalar {length : ℝ} (lower : 108 ≤ length) :
    exp (3 * (3 / 32) * length) ≤
      exp (centralSingletonEffective * length - centralSingletonWidth length) *
      (0.375 * centralSingletonPrimeCoefficient (centralSingletonWidth length) *
        (centralSingletonPrimeCoefficient (centralSingletonWidth length) + exp (-centralSingletonWidth length)) *
        centralSingletonPrimeCoefficient ((21 / 80) * length / 2)) := by
  let w := centralSingletonWidth length
  let q := centralSingletonPrimeCoefficient ((21 / 80) * length / 2)
  let p := centralSingletonPrimeCoefficient w
  have lengthPos : 0 < length := by linarith only [lower]
  have wBounds := centralSingleton_width_bounds lower
  have wPos : 0 < w := (by norm_num : (0 : ℝ) < 7).trans_le wBounds.1
  have otherPos : 0 < ((21 / 80 : ℝ) * length / 2) := by positivity
  have pLower : 14 / length ≤ p := by
    unfold p centralSingletonPrimeCoefficient
    have core := one_div_le_one_div_of_le wPos (show w ≤ length / 14 from wBounds.2)
    have larger : (1 : ℝ) / w ≤ (1 + 1.5 / w) / w :=
      div_le_div_of_nonneg_right (le_add_of_nonneg_right (by positivity)) wPos.le
    convert core.trans larger using 1 <;> ring
  have qLower : 7 / length ≤ q := by
    unfold q centralSingletonPrimeCoefficient
    have diluted : ((21 / 80 : ℝ) * length / 2) ≤ length / 7 := by linarith only [lengthPos.le]
    have core := one_div_le_one_div_of_le otherPos diluted
    have larger : (1 : ℝ) / ((21 / 80) * length / 2) ≤
        (1 + 1.5 / ((21 / 80) * length / 2)) / ((21 / 80) * length / 2) :=
      div_le_div_of_nonneg_right (le_add_of_nonneg_right (by positivity)) otherPos.le
    convert core.trans larger using 1 <;> ring
  have pBound : 0.375 * (14 / length) * (14 / length) * (7 / length) ≤
      0.375 * p * (p + exp (-w)) * q := by
    have oneMore : 14 / length ≤ p + exp (-w) := pLower.trans (le_add_of_nonneg_right (exp_pos _).le)
    have pair := mul_le_mul pLower oneMore (show 0 ≤ 14 / length by positivity)
      ((centralSingleton_primeCoeff_positive wPos).le)
    have triple := mul_le_mul pair qLower (show 0 ≤ 7 / length by positivity)
      (mul_nonneg (centralSingleton_primeCoeff_positive wPos).le
        ((show 0 ≤ 14 / length by positivity).trans oneMore))
    convert mul_le_mul_of_nonneg_left triple (show (0 : ℝ) ≤ 0.375 by norm_num) using 1 <;> ring
  let gap := centralSingletonEffective * length - w - 3 * (3 / 32) * length
  have gapLower : (61 / 500) * length ≤ gap := by
    unfold gap w centralSingletonWidth centralSingletonEffective
    linarith only [lengthPos.le]
  have series := sum_le_exp_of_nonneg (x := (61 / 500) * length) (by positivity) 6
  norm_num [sum_range_succ, Nat.factorial] at series
  have taylor : ((61 / 500) * length)^5 / 120 ≤ exp gap := by
    refine (le_trans ?_ series).trans (exp_le_exp.mpr gapLower)
    have a : 0 ≤ ((61 / 500) * length : ℝ)^2 := by positivity
    have b : 0 ≤ ((61 / 500) * length : ℝ)^3 := by positivity
    have c : 0 ≤ ((61 / 500) * length : ℝ)^4 := by positivity
    nlinarith only [a, b, c, lengthPos.le]
  have growth : length^3 / (0.375 * 14^2 * 7) ≤ exp gap := by
    have square := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 108) lower 2
    have degree := mul_le_mul_of_nonneg_right square (show 0 ≤ length^3 by positivity)
    calc
      _ = (1 / (0.375 * 14^2 * 7)) * length^3 := by ring
      _ ≤ (((61 / 500)^5 / 120) * 108^2) * length^3 := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = (((61 / 500)^5 / 120)) * (108^2 * length^3) := by ring
      _ ≤ (((61 / 500)^5 / 120)) * (length^2 * length^3) := mul_le_mul_of_nonneg_left degree (by norm_num)
      _ = ((61 / 500) * length)^5 / 120 := by ring
      _ ≤ _ := taylor
  have ratio : 1 ≤ exp gap * (0.375 * p * (p + exp (-w)) * q) := by
    have smaller : 0 ≤ 0.375 * (14 / length) * (14 / length) * (7 / length) := by positivity
    refine le_trans ?_ (mul_le_mul growth pBound smaller (exp_pos _).le)
    field_simp [lengthPos.ne'] <;> ring_nf <;> norm_num
  have product := mul_le_mul_of_nonneg_left ratio (exp_pos (3 * (3 / 32) * length)).le
  calc
    _ ≤ exp (3 * (3 / 32) * length) * (exp gap * (0.375 * p * (p + exp (-w)) * q)) := by simpa only [mul_one] using product
    _ = _ := by
      rw [← mul_assoc, ← exp_add]
      simp only [gap, w, p, q]
      ring_nf

#print axioms centralSingleton_root_scalar

end
end UnifiedSievePilot
