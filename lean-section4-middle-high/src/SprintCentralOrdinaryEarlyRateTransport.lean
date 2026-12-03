import SprintCentralOrdinaryEarlyFrozenRate

namespace UnifiedSievePilot

open Real

theorem centralEarly_linear_window_scale {length slope offset : ℝ}
    (height : 90 ≤ length) (offsetNN : 0 ≤ offset) :
    length / 90 * (slope * 90 - offset) ≤ slope * length - offset := by
  have shiftNN : 0 ≤ length - 90 := sub_nonneg.mpr height
  nlinarith only [mul_nonneg shiftNN offsetNN]

theorem centralEarly_max_window_scale {length oldFirst oldSecond first second : ℝ}
    (firstBound : length / 90 * oldFirst ≤ first)
    (secondBound : length / 90 * oldSecond ≤ second) :
    length / 90 * max oldFirst oldSecond ≤ max first second := by
  rcases le_total oldFirst oldSecond with le | le
  · rw [max_eq_right le]
    exact secondBound.trans (le_max_right _ _)
  · rw [max_eq_left le]
    exact firstBound.trans (le_max_left _ _)

theorem centralEarly_prime_price_scale {length oldWindow window : ℝ}
    (height : 90 ≤ length) (oldPositive : 0 < oldWindow)
    (windowScale : length / 90 * oldWindow ≤ window) :
    1 / window ≤ (90 / length) * (1 / oldWindow) ∧
      centralEarlyPrimeDensityPrice window ≤ (90 / length) * centralEarlyPrimeDensityPrice oldWindow := by
  have lengthPositive : 0 < length := (by norm_num : (0 : ℝ) < 90).trans_le height
  have scaledPositive : 0 < length / 90 * oldWindow := by positivity
  have reciprocalCompare := one_div_le_one_div_of_le scaledPositive windowScale
  have windowPositive := scaledPositive.trans_le windowScale
  have reciprocalEq : 1 / (length / 90 * oldWindow) = (90 / length) * (1 / oldWindow) := by
    field_simp [lengthPositive.ne', oldPositive.ne'] <;> ring
  rw [reciprocalEq] at reciprocalCompare
  have unscaled : oldWindow ≤ window := by
    calc
      oldWindow = 1 * oldWindow := (one_mul _).symm
      _ ≤ length / 90 * oldWindow := mul_le_mul_of_nonneg_right
        ((le_div_iff₀ (by norm_num : (0 : ℝ) < 90)).mpr (by linarith)) oldPositive.le
      _ ≤ window := windowScale
  have correction : 1 + 1.5 / window ≤ 1 + 1.5 / oldWindow :=
    add_le_add le_rfl (div_le_div_of_nonneg_left (by norm_num) oldPositive unscaled)
  have result := mul_le_mul correction reciprocalCompare (by positivity : 0 ≤ 1 / window)
    (by positivity : 0 ≤ 1 + 1.5 / oldWindow)
  constructor
  · exact reciprocalCompare
  · unfold centralEarlyPrimeDensityPrice
    simp only [div_eq_mul_inv, one_mul] at result ⊢
    convert result using 1 <;> ring

theorem centralEarly_prime_price_min_scale {length oldWindow oldThreshold window threshold : ℝ}
    (height : 90 ≤ length) (oldWindowPositive : 0 < oldWindow) (oldThresholdPositive : 0 < oldThreshold)
    (windowScale : length / 90 * oldWindow ≤ window)
    (thresholdScale : length / 90 * oldThreshold ≤ threshold) :
    min (1 / threshold) (centralEarlyPrimeDensityPrice window) ≤
      (90 / length) * min (1 / oldThreshold) (centralEarlyPrimeDensityPrice oldWindow) := by
  have reciprocal := (centralEarly_prime_price_scale height oldThresholdPositive thresholdScale).1
  have density := (centralEarly_prime_price_scale height oldWindowPositive windowScale).2
  rcases le_total (1 / oldThreshold) (centralEarlyPrimeDensityPrice oldWindow) with order | order
  · rw [min_eq_left order]
    exact (min_le_left _ _).trans reciprocal
  · rw [min_eq_right order]
    exact (min_le_right _ _).trans density

#print axioms centralEarly_prime_price_min_scale

end UnifiedSievePilot
