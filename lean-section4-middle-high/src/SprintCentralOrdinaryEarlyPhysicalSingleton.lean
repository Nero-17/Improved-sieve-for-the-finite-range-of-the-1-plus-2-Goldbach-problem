import SprintCentralOrdinaryEarlyPhysicalSingletonAbel
import SprintCentralOrdinaryEarlyOtherCharges
import SprintCentralOrdinaryEarlyRateTransport

namespace UnifiedSievePilot

open Real Finset ChenSections ChenSections.LowerRowProof
open scoped Classical BigOperators

noncomputable section

def centralEarlySingletonDecay (length : ℝ) : ℝ :=
  (90 / length)^3 *
    exp (-(((centralEarlyTestedSlope - 21 / 80 : ℚ) : ℝ) / 3) * (length - 90))

private theorem centralEarly_exp_one_over_scale {length rate : ℝ}
    (lower : 90 ≤ length) (rateLarge : 1 / 90 ≤ rate) :
    exp (-rate * length) ≤ (90 / length) * exp (-rate * 90) := by
  have lengthPositive : 0 < length := by linarith only [lower]
  have positive : 0 ≤ length - 90 := sub_nonneg.mpr lower
  have scaled := mul_le_mul_of_nonneg_right rateLarge positive
  have comparison := add_one_le_exp (rate * (length - 90))
  have exponential : length / 90 ≤ exp (rate * (length - 90)) := by linarith only [scaled, comparison]
  have inverse := one_div_le_one_div_of_le (show 0 < length / 90 by positivity) exponential
  have rearrange : 1 / (length / 90) = 90 / length := by field_simp [lengthPositive.ne']
  rw [rearrange, one_div, ← exp_neg] at inverse
  have multiplied := mul_le_mul_of_nonneg_right inverse (exp_pos (-rate * 90)).le
  rw [← exp_add, show -(rate * (length - 90)) + -rate * 90 = -rate * length by ring] at multiplied
  exact multiplied

private theorem centralEarly_singleton_root_anchor :
    exp (((3 * centralEarlyFrozenCutoff - centralEarlyTestedSlope * 90 : ℚ) : ℝ)) ≤
      centralEarlySingleAnchorAt (3 / 32) / 2 := by
  let bound := centralLateAPExp (Bound.exact (3 * centralEarlyFrozenCutoff - centralEarlyTestedSlope * 90))
  let target := centralEarlySingleAnchorAtBound (3 / 32)
  have tests : bound.valid = true ∧ target.valid = true ∧ bound.hi ≤ target.lo / 2 := by decide +kernel
  have result := (bound.sound tests.1).2.trans ((Rat.cast_le (K := ℝ)).mpr tests.2.2)
  calc
    _ ≤ (target.lo : ℝ) / 2 := by simpa only [Rat.cast_div, Rat.cast_ofNat] using result
    _ ≤ _ := div_le_div_of_nonneg_right (target.sound tests.2.1).1 (by norm_num)

theorem centralEarly_singleton_root_normalized {length : ℝ} (lower : 90 ≤ length) :
    exp ((3 * (3 / 32) - centralEarlySingletonEffective) * length) ≤
      (centralEarlySingleAnchorAt (3 / 32) / 2) * centralEarlySingletonDecay length := by
  let widthRate := (((centralEarlyTestedSlope - 21 / 80 : ℚ) : ℝ) / 3)
  let rate := (centralEarlySingletonEffective - 3 * (3 / 32) - widthRate) / 3
  have rateLarge : 1 / 90 ≤ rate := by norm_num [rate, widthRate, centralEarlyTestedSlope, centralEarlySingletonEffective]
  have decayOne := centralEarly_exp_one_over_scale lower rateLarge
  have pure : exp (-rate * (length - 90)) ≤ 90 / length := by
    have multiplied := mul_le_mul_of_nonneg_right decayOne (exp_pos (rate * 90)).le
    rw [← exp_add, show -rate * length + rate * 90 = -rate * (length - 90) by ring] at multiplied
    rw [mul_assoc, ← exp_add, show -rate * 90 + rate * 90 = 0 by ring, exp_zero, mul_one] at multiplied
    exact multiplied
  have cubic := pow_le_pow_left₀ (exp_pos _).le pure 3
  have decomposition :
      exp ((3 * (3 / 32) - centralEarlySingletonEffective) * length) =
        exp (((3 * centralEarlyFrozenCutoff - centralEarlyTestedSlope * 90 : ℚ) : ℝ)) *
          (exp (-rate * (length - 90))^3 * exp (-widthRate * (length - 90))) := by
    rw [← exp_nat_mul, ← exp_add, ← exp_add]
    congr 1
    unfold rate widthRate centralEarlyTestedSlope centralEarlyFrozenCutoff centralEarlySingletonEffective
    push_cast
    ring
  rw [decomposition]
  exact mul_le_mul centralEarly_singleton_root_anchor
    (mul_le_mul_of_nonneg_right cubic (exp_pos _).le) (by positivity)
    ((exp_pos _).le.trans centralEarly_singleton_root_anchor)

theorem centralEarly_singleton_marked_normalized {length : ℝ} (lower : 90 ≤ length) :
    let width := centralEarlySingletonWidth length
    let P := centralSingletonPrimeCoefficient width
    exp (-width) * ((3 / 4) * P * (P + exp (-width)) *
      (exp (-((21 / 80) * length) / 6) + centralSingletonPrimeCoefficient (((21 / 80) * length) / 2))) ≤
        (centralEarlySingleAnchorAt (21 / 80) / 2) * centralEarlySingletonDecay length := by
  intro width P
  let rate := (centralEarlySingletonEffective - 21 / 80) / 3
  let oldWidth := rate * 90
  let ratio := 90 / length
  let expAnchor := exp (-rate * 90)
  let secondRate : ℝ := (21 / 80) / 6
  have lengthPositive : 0 < length := by linarith only [lower]
  have ratioNN : 0 ≤ ratio := by unfold ratio; positivity
  have rLarge : 1 / 90 ≤ rate := by norm_num [rate, centralEarlySingletonEffective]
  have widthEq : width = rate * length := by unfold width centralEarlySingletonWidth rate; ring
  have widthOldPositive : 0 < oldWidth := by unfold oldWidth; nlinarith only [rLarge]
  have shapeScale : length / 90 * oldWidth ≤ width := by rw [widthEq]; unfold oldWidth; ring_nf; rfl
  have shape := (centralEarly_prime_price_scale lower widthOldPositive shapeScale).2
  have priceReady : P ≤ ratio * centralEarlyPrimeDensityPrice oldWidth := shape
  have widthExp : exp (-width) ≤ ratio * expAnchor := by
    rw [widthEq, ← neg_mul]
    exact centralEarly_exp_one_over_scale lower rLarge
  have addPrice : P + exp (-width) ≤ ratio * (centralEarlyPrimeDensityPrice oldWidth + expAnchor) := by
    rw [mul_add]; exact add_le_add priceReady widthExp
  have markScale : length / 90 * ((21 / 80 : ℝ) * 45) ≤ (21 / 80) * length / 2 := by ring_nf; rfl
  have markPrice := (centralEarly_prime_price_scale lower (by norm_num : (0 : ℝ) < (21 / 80) * 45) markScale).2
  have markExp : exp (-((21 / 80) * length) / 6) ≤ ratio * exp (-((21 / 80) * 90) / 6) := by
    have converted := centralEarly_exp_one_over_scale lower (show 1 / 90 ≤ secondRate by norm_num [secondRate])
    convert converted using 2 <;> unfold secondRate <;> ring
  have outer : exp (-((21 / 80) * length) / 6) + centralSingletonPrimeCoefficient (((21 / 80) * length) / 2) ≤
      ratio * (exp (-((21 / 80) * 90) / 6) + centralEarlyPrimeDensityPrice ((21 / 80) * 45)) := by
    rw [mul_add]; exact add_le_add markExp markPrice
  have widthExpEq : exp (-width) = expAnchor * exp (-rate * (length - 90)) := by
    rw [← exp_add, widthEq]; congr 1; ring
  have Ppositive : 0 < P := centralSingleton_primeCoeff_positive ((by norm_num : (0 : ℝ) < 6.4).trans_le
    (centralEarly_single_width_bound lower))
  have oldPpositive : 0 < centralEarlyPrimeDensityPrice oldWidth := centralSingleton_primeCoeff_positive widthOldPositive
  have markPpositive : 0 < centralSingletonPrimeCoefficient (((21 / 80) * length) / 2) :=
    centralSingleton_primeCoeff_positive (by positivity)
  have combined :
      (3 / 4) * P * (P + exp (-width)) *
        (exp (-((21 / 80) * length) / 6) + centralSingletonPrimeCoefficient (((21 / 80) * length) / 2)) ≤
      (3 / 4) * (ratio * centralEarlyPrimeDensityPrice oldWidth) *
        (ratio * (centralEarlyPrimeDensityPrice oldWidth + expAnchor)) *
        (ratio * (exp (-((21 / 80) * 90) / 6) + centralEarlyPrimeDensityPrice ((21 / 80) * 45))) := by
    gcongr
  refine (mul_le_mul_of_nonneg_left combined (exp_pos _).le).trans_eq ?_
  unfold centralEarlySingletonDecay centralEarlySingleAnchorAt
  rw [widthExpEq]
  have anchorWidth : (((centralEarlyTestedSlope - 21 / 80) * 30 : ℚ) : ℝ) = oldWidth := by
    unfold oldWidth rate centralEarlySingletonEffective centralEarlyTestedSlope
    norm_num
  have anchorMark : ((21 / 80 : ℚ) : ℝ) = 21 / 80 := by norm_num
  have slopeRate : (((centralEarlyTestedSlope - 21 / 80 : ℚ) : ℝ) / 3) = rate := by
    unfold rate centralEarlySingletonEffective centralEarlyTestedSlope
    norm_num
  have anchorExp : exp (-oldWidth) = expAnchor := by
    unfold oldWidth expAnchor
    rw [neg_mul]
  dsimp only
  rw [anchorWidth, anchorMark, slopeRate, anchorExp]
  rw [show -(21 / 80 * 90 : ℝ) / 6 = -(21 / 80 : ℝ) * 90 / 6 by ring]
  dsimp only [ratio]
  ring

#print axioms centralEarly_singleton_marked_normalized
#print axioms centralEarly_singleton_root_normalized

end
end UnifiedSievePilot
