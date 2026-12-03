import SprintTailQuadraturePolynomial

namespace UnifiedSievePilot

open Finset Polynomial
open scoped Polynomial

noncomputable section

private theorem tailFiniteGeometric (ratio : ℝ) (count : ℕ) :
    (1 - ratio) * (∑ degree ∈ range count, ratio ^ degree) = 1 - ratio ^ count := by
  induction count with
  | zero => simp
  | succ count previous =>
    rw [sum_range_succ, mul_add, previous, pow_succ]
    ring

/-- A simultaneous rigorous enclosure of the four shifted reciprocals used
in the numerical quadrature. The expansion is always below the reciprocal. -/
theorem tailReciprocalApprox_error (offset orientation : ℚ) {value : ℝ}
    (offsetLarge : 23 / 15 ≤ (offset : ℝ))
    (orientationUnit : |(orientation : ℝ)| = 1)
    (nonnegative : 0 ≤ value) (upper : value ≤ 16 / 15) :
    let denominator := (offset : ℝ) + (orientation : ℝ) * (value - 8 / 15)
    let approximation := aeval value (tailReciprocalApprox (8 / 15) offset orientation)
    0 ≤ approximation ∧ approximation ≤ 1 / denominator ∧
      1 / denominator ≤ approximation + 1 / 20000000 := by
  intro denominator approximation
  have offsetPositive : (0 : ℝ) < offset := by linarith only [offsetLarge]
  let ratio := -(orientation : ℝ) * (value - 8 / 15) / (offset : ℝ)
  have displacement : |value - 8 / 15| ≤ 8 / 15 :=
    abs_le.mpr ⟨by linarith only [nonnegative], by linarith only [upper]⟩
  have denominatorLarge : 1 ≤ denominator := by
    have signedBound : |(orientation : ℝ) * (value - 8 / 15)| ≤ 8 / 15 := by
      rwa [abs_mul, orientationUnit, one_mul]
    dsimp [denominator]
    linarith only [(abs_le.mp signedBound).1, offsetLarge]
  have denominatorPositive : 0 < denominator := zero_lt_one.trans_le denominatorLarge
  have ratioSmall : |ratio| ≤ 8 / 23 := by
    unfold ratio
    rw [abs_div, abs_mul, abs_neg, orientationUnit, one_mul, abs_of_pos offsetPositive]
    apply (div_le_iff₀ offsetPositive).mpr
    linarith only [displacement, offsetLarge]
  have approximationEq : approximation = (∑ degree ∈ range 16, ratio ^ degree) / (offset : ℝ) := by
    unfold approximation tailReciprocalApprox
    rw [map_sum, sum_div]
    apply sum_congr rfl
    intro degree _
    simp only [map_mul, map_pow, map_sub, Polynomial.aeval_C, Polynomial.aeval_X]
    change (((-orientation) ^ degree / offset ^ (degree + 1) : ℚ) : ℝ) *
      (value - ((8 / 15 : ℚ) : ℝ)) ^ degree = ratio ^ degree / (offset : ℝ)
    unfold ratio
    push_cast
    rw [div_pow, mul_pow, pow_succ (offset : ℝ) degree]
    ring
  have denominatorEq : denominator = (1 - ratio) * (offset : ℝ) := by
    unfold denominator ratio
    field_simp
    <;> ring
  have normalized : approximation = (1 - ratio^16) / denominator := by
    apply (eq_div_iff denominatorPositive.ne').mpr
    calc
      _ = (∑ degree ∈ range 16, ratio ^ degree) * (1 - ratio) := by
        rw [approximationEq, denominatorEq]
        field_simp
      _ = _ := by rw [mul_comm, tailFiniteGeometric]
  have powerNonnegative : 0 ≤ ratio ^ 16 := by positivity
  have powerUpper : ratio ^ 16 ≤ 1 / 20000000 := by
    have compared := pow_le_pow_left₀ (abs_nonneg ratio) ratioSmall 16
    rw [← abs_pow, abs_of_nonneg powerNonnegative] at compared
    exact compared.trans (by norm_num)
  rw [normalized]
  refine ⟨div_nonneg (by linarith only [powerUpper]) denominatorPositive.le,
    div_le_div_of_nonneg_right (by linarith only [powerNonnegative]) denominatorPositive.le, ?_⟩
  have error : ratio ^ 16 / denominator ≤ 1 / 20000000 :=
    (div_le_iff₀ denominatorPositive).mpr (by linarith only [powerUpper, denominatorLarge])
  rw [sub_div]
  linarith only [error]

#print axioms tailReciprocalApprox_error

end

end UnifiedSievePilot
