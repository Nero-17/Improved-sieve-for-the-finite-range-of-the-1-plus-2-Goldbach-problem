import SprintCentralSieve
import Mathlib.Analysis.Complex.ExponentialBounds

namespace UnifiedSievePilot

open Real Set

noncomputable section

private def centralDistributionChord (length : ℝ) : ℝ :=
  0.00908610 + ((length - 90) / 18) * (0.01217801 - 0.00908610)

theorem central_distribution_price_lower_chord {length : ℝ} (lower : 90 ≤ length)
    (upper : length ≤ 108) :
    centralDistributionChord length - 0.00205567 ≤ centralDistributionPrice length := by
  let shift := length - 90
  have shiftNonnegative : 0 ≤ shift := sub_nonneg.mpr lower
  have shiftUpper : shift ≤ 18 := by dsimp [shift]; linarith only [upper]
  have reconstruct : length = shift + 90 := by dsimp [shift]; ring
  have lengthPositive : 0 < length := by linarith only [lower]
  have shiftedPositive : (0 : ℝ) < shift + 24 := by positivity
  have squareBound : shift ^ 2 ≤ 18 * shift := by
    nlinarith only [mul_nonneg shiftNonnegative (sub_nonneg.mpr shiftUpper)]
  have cubeBound : shift ^ 3 ≤ 324 * shift := by
    have first : shift ^ 3 ≤ 18 * shift ^ 2 := by
      nlinarith only [mul_nonneg (sq_nonneg shift) (sub_nonneg.mpr shiftUpper)]
    linarith only [first, squareBound]
  have coefficient :
      (centralDistributionChord length - 0.00205567) * length * (shift + 24) ≤
        (1.157 * (shift + 24) + 0.69 * (shift - 18)) := by
    rw [reconstruct]
    unfold centralDistributionChord
    rw [show shift + 90 - 90 = shift by ring]
    nlinarith only [squareBound, cubeBound, shiftNonnegative]
  have numeratorEq : (1.157 + 0.69 * (length - 108) / (length - 66)) =
      (1.157 * (shift + 24) + 0.69 * (shift - 18)) / (shift + 24) := by
    rw [reconstruct]
    rw [show shift + 90 - 108 = shift - 18 by ring,
      show shift + 90 - 66 = shift + 24 by ring]
    field_simp [shiftedPositive.ne']
    <;> ring
  have numeratorNonnegative : 0 ≤ 1.157 + 0.69 * (length - 108) / (length - 66) := by
    rw [numeratorEq]
    exact div_nonneg (by linarith only [shiftNonnegative]) shiftedPositive.le
  have denominatorPositive : 0 < length + 0.0007 * (length - 90) * (length - 108) := by
    rw [reconstruct]
    rw [show shift + 90 + 0.0007 * (shift + 90 - 90) * (shift + 90 - 108) =
      90 + 0.9874 * shift + 0.0007 * shift ^ 2 by ring]
    positivity
  have denominatorLe : length + 0.0007 * (length - 90) * (length - 108) ≤ length := by
    have term : 0.0007 * (length - 90) * (length - 108) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by norm_num) (sub_nonneg.mpr lower))
        (sub_nonpos.mpr upper)
    linarith only [term]
  unfold centralDistributionPrice
  calc
    _ ≤ (1.157 + 0.69 * (length - 108) / (length - 66)) / length := by
      apply (le_div_iff₀ lengthPositive).mpr
      rw [numeratorEq]
      exact (le_div_iff₀ shiftedPositive).mpr coefficient
    _ ≤ _ := div_le_div_of_nonneg_left numeratorNonnegative denominatorPositive denominatorLe

/-- The central allowance pays the convex distribution bound after the
saved amount from the stronger square on the first segment. -/
theorem central_distribution_of_convex {cost : ℝ → ℝ}
    (convex : ConvexOn ℝ (Icc (90 : ℝ) 108) cost)
    (at90 : cost 90 ≤ 0.00908610) (at108 : cost 108 ≤ 0.01217801)
    {length : ℝ} (lower : 90 ≤ length) (upper : length ≤ 108) :
    cost length - 0.00205567 ≤ centralDistributionPrice length := by
  have leftWeight : 0 ≤ (108 - length) / 18 := div_nonneg (sub_nonneg.mpr upper) (by norm_num)
  have rightWeight : 0 ≤ (length - 90) / 18 := div_nonneg (sub_nonneg.mpr lower) (by norm_num)
  have weights : (108 - length) / 18 + (length - 90) / 18 = 1 := by ring
  have convexBound := convex.2 (show (90 : ℝ) ∈ Icc (90 : ℝ) 108 by norm_num)
    (show (108 : ℝ) ∈ Icc (90 : ℝ) 108 by norm_num) leftWeight rightWeight weights
  simp only [smul_eq_mul] at convexBound
  rw [show (108 - length) / 18 * 90 + (length - 90) / 18 * 108 = length by ring] at convexBound
  have chord : cost length ≤ centralDistributionChord length := by
    calc
      _ ≤ ((108 - length) / 18) * cost 90 + ((length - 90) / 18) * cost 108 := convexBound
      _ ≤ ((108 - length) / 18) * 0.00908610 + ((length - 90) / 18) * 0.01217801 :=
        add_le_add (mul_le_mul_of_nonneg_left at90 leftWeight)
          (mul_le_mul_of_nonneg_left at108 rightWeight)
      _ = _ := by unfold centralDistributionChord; ring
  exact (sub_le_sub_right chord _).trans (central_distribution_price_lower_chord lower upper)

/-- Beyond 108 the ordinary exponential allowance is bounded by the
same rational price used on the first segment. -/
theorem central_distribution_exponential_le_price {length : ℝ} (lower : 108 ≤ length) :
    1.157 * exp (-0.0007 * (length - 108)) / length ≤ centralDistributionPrice length := by
  let decay := 0.0007 * (length - 108)
  have lengthPositive : 0 < length := by linarith only [lower]
  have decayNonnegative : 0 ≤ decay := mul_nonneg (by norm_num) (sub_nonneg.mpr lower)
  have differenceNonnegative : 0 ≤ length - 90 := by linarith only [lower]
  have denominatorPositive : 0 < length + 0.0007 * (length - 90) * (length - 108) := by
    positivity
  have denominatorLe : length + 0.0007 * (length - 90) * (length - 108) ≤ length * exp decay := by
    calc
      _ = length + (length - 90) * decay := by unfold decay; ring
      _ ≤ length * (1 + decay) := by
        nlinarith only [mul_le_mul_of_nonneg_right (show length - 90 ≤ length by linarith) decayNonnegative]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (by simpa only [add_comm] using add_one_le_exp decay) lengthPositive.le
  have numeratorLe : (1.157 : ℝ) ≤ 1.157 + 0.69 * (length - 108) / (length - 66) := by
    have difference : 0 ≤ length - 108 := sub_nonneg.mpr lower
    have offset : 0 < length - 66 := by linarith only [lower]
    exact le_add_of_nonneg_right (by positivity)
  unfold centralDistributionPrice
  calc
    _ = 1.157 / (length * exp decay) := by
      rw [show -0.0007 * (length - 108) = -decay by unfold decay; ring, exp_neg]
      field_simp [lengthPositive.ne', (exp_pos decay).ne']
    _ ≤ 1.157 / (length + 0.0007 * (length - 90) * (length - 108)) :=
      div_le_div_of_nonneg_left (by norm_num) denominatorPositive denominatorLe
    _ ≤ _ := div_le_div_of_nonneg_right numeratorLe denominatorPositive.le

#print axioms central_distribution_of_convex
#print axioms central_distribution_exponential_le_price

end

end UnifiedSievePilot
