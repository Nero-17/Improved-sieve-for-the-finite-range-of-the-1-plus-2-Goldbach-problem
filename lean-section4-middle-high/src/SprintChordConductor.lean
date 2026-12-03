import SprintChordSquare
import SprintChordMoments

namespace UnifiedSievePilot

open Real
open scoped BigOperators

noncomputable section

/-- The actual radius makes the factor q times the square of the radius
independent of the marked prime. -/
theorem sprintChordRadius_square {length : ℝ} {mark : ℕ}
    (lengthPositive : 0 < length) (markPositive : 0 < mark) :
    (mark : ℝ) * ordinaryMarkedSquareRadius length mark ^ 2 =
      (146 / 100 : ℝ) ^ 2 * exp (length / 2) / length := by
  have markRealPositive : (0 : ℝ) < mark := by exact_mod_cast markPositive
  unfold ordinaryMarkedSquareRadius
  rw [div_pow, mul_pow, Real.sq_sqrt (mul_nonneg lengthPositive.le markRealPositive.le), ← Real.exp_nat_mul]
  push_cast
  rw [show (2 : ℝ) * (length / 4) = length / 2 by ring]
  field_simp [lengthPositive.ne', markRealPositive.ne'] <;> ring

/-- The outer mark contributes log q to the character conductor. This
identity allows that term to be combined with the two Selberg log moments. -/
theorem sprintChord_radius_log_mark {length : ℝ} {mark : ℕ}
    (lengthPositive : 0 < length) (markPositive : 0 < mark) :
    log (mark : ℝ) = length / 2 + 2 * log (146 / 100 : ℝ) - log length -
      2 * log (ordinaryMarkedSquareRadius length mark) := by
  have markRealPositive : (0 : ℝ) < mark := by exact_mod_cast markPositive
  have radiusPositive : 0 < ordinaryMarkedSquareRadius length mark := by
    unfold ordinaryMarkedSquareRadius
    exact div_pos (mul_pos (by norm_num) (exp_pos _)) (sqrt_pos.mpr (mul_pos lengthPositive markRealPositive))
  have ratio := congrArg log (sprintChordRadius_square lengthPositive markPositive)
  rw [Real.log_mul markRealPositive.ne' (pow_ne_zero _ radiusPositive.ne'), Real.log_pow,
    Real.log_div (mul_ne_zero (by norm_num) (exp_pos _).ne') lengthPositive.ne',
    Real.log_mul (by norm_num) (exp_pos _).ne', Real.log_pow, Real.log_exp] at ratio
  push_cast at ratio
  linarith only [ratio]

theorem sprintChord_square_conductor_cutoff {length : ℝ} {mark : ℕ}
    (lengthLower : (4283 / 100 : ℝ) ≤ length) (markPositive : 0 < mark) :
    15 * (mark : ℝ) * ordinaryMarkedSquareRadius length mark ^ 2 < exp (length / 2) := by
  have lengthPositive : 0 < length := by linarith only [lengthLower]
  rw [mul_assoc, sprintChordRadius_square lengthPositive markPositive, ← mul_div_assoc,
    ← mul_assoc]
  apply (div_lt_iff₀ lengthPositive).mpr
  rw [mul_comm (exp (length / 2)) length]
  exact mul_lt_mul_of_pos_right (by nlinarith only [lengthLower]) (exp_pos _)

private theorem sprintChordChordRange_exp_upper : exp (3 / 2 : ℝ) ≤ 9 / 2 ∧
    exp (13 / 8 : ℝ) ≤ 51 / 10 := by
  have seriesLow := Real.exp_bound' (x := (3 / 4 : ℝ)) (n := 10)
    (by norm_num) (by norm_num) (by decide)
  have seriesHigh := Real.exp_bound' (x := (13 / 16 : ℝ)) (n := 10)
    (by norm_num) (by norm_num) (by decide)
  norm_num [Finset.sum_range_succ, Nat.factorial] at seriesLow seriesHigh
  have low : exp (3 / 4 : ℝ) ≤ 53 / 25 := by linarith only [seriesLow]
  have high : exp (13 / 16 : ℝ) ≤ 1129 / 500 := by linarith only [seriesHigh]
  constructor
  · calc
      _ = exp (3 / 4 : ℝ) ^ 2 := by rw [← Real.exp_nat_mul]; congr 1; norm_num
      _ ≤ (53 / 25 : ℝ) ^ 2 := pow_le_pow_left₀ (exp_pos _).le low 2
      _ ≤ _ := by norm_num
  · calc
      _ = exp (13 / 16 : ℝ) ^ 2 := by rw [← Real.exp_nat_mul]; congr 1; norm_num
      _ ≤ (1129 / 500 : ℝ) ^ 2 := pow_le_pow_left₀ (exp_pos _).le high 2
      _ ≤ _ := by norm_num

/-- All 43 marked-square chord rows have a square radius below the prime
cutoff, so only the integer radius controls the squarefree support. -/
theorem sprintChordChordRange_radius_le_cutoff {length : ℝ} {mark : ℕ}
    (left : (50 : ℝ) ≤ length) (right : length ≤ 65)
    (markHigh : exp ((21 / 80 : ℝ) * length) < (mark : ℝ)) :
    ordinaryMarkedSquareRadius length mark ≤ exp ((3 / 32 : ℝ) * length) := by
  have lengthPositive : 0 < length := by linarith only [left]
  have markRealPositive : (0 : ℝ) < mark := (exp_pos _).trans markHigh
  have markPositive : 0 < mark := Nat.cast_pos.mp markRealPositive
  have radiusPositive : 0 < ordinaryMarkedSquareRadius length mark := by
    unfold ordinaryMarkedSquareRadius
    exact div_pos (mul_pos (by norm_num) (exp_pos _)) (sqrt_pos.mpr (mul_pos lengthPositive markRealPositive))
  have coefficient : (146 / 100 : ℝ) ^ 2 * exp (length / 20) ≤ length := by
    by_cases lower : length ≤ 60
    · have exponential : exp (length / 20) ≤ (9 / 2 : ℝ) ^ 2 := by
        calc
          _ ≤ exp 3 := exp_le_exp.mpr (by linarith only [lower])
          _ = exp (3 / 2 : ℝ) ^ 2 := by rw [← Real.exp_nat_mul]; congr 1; norm_num
          _ ≤ _ := pow_le_pow_left₀ (exp_pos _).le sprintChordChordRange_exp_upper.1 2
      have rate := mul_le_mul_of_nonneg_left exponential (by norm_num : 0 ≤ (146 / 100 : ℝ) ^ 2)
      linarith only [rate, left]
    · have exponential : exp (length / 20) ≤ (51 / 10 : ℝ) ^ 2 := by
        calc
          _ ≤ exp (13 / 4 : ℝ) := exp_le_exp.mpr (by linarith only [right])
          _ = exp (13 / 8 : ℝ) ^ 2 := by rw [← Real.exp_nat_mul]; congr 1; norm_num
          _ ≤ _ := pow_le_pow_left₀ (exp_pos _).le sprintChordChordRange_exp_upper.2 2
      have rate := mul_le_mul_of_nonneg_left exponential (by norm_num : 0 ≤ (146 / 100 : ℝ) ^ 2)
      linarith only [rate, (lt_of_not_ge lower).le]
  have squaring : ordinaryMarkedSquareRadius length mark ^ 2 ≤ exp ((3 / 32 : ℝ) * length) ^ 2 := by
    apply le_of_mul_le_mul_left _ markRealPositive
    rw [sprintChordRadius_square lengthPositive markPositive]
    calc
      _ = ((146 / 100 : ℝ) ^ 2 * exp (length / 20) / length) *
          (exp ((21 / 80 : ℝ) * length) * exp ((3 / 32 : ℝ) * length) ^ 2) := by
        rw [← Real.exp_nat_mul, ← exp_add]
        rw [show length / 2 = length / 20 + ((21 / 80 : ℝ) * length + (2 : ℝ) * ((3 / 32 : ℝ) * length)) by ring,
          exp_add]
        ring
      _ ≤ _ := by
        have rate := (div_le_one lengthPositive).mpr coefficient
        have positiveProduct : 0 ≤ exp ((21 / 80 : ℝ) * length) * exp ((3 / 32 : ℝ) * length) ^ 2 :=
          mul_nonneg (exp_pos _).le (sq_nonneg _)
        have unmarked := mul_le_of_le_one_left positiveProduct rate
        exact unmarked.trans (mul_le_mul_of_nonneg_right markHigh.le (sq_nonneg _))
  by_contra! smallCutoff
  have gap := mul_pos (sub_pos.mpr smallCutoff) (add_pos radiusPositive (exp_pos ((3 / 32 : ℝ) * length)))
  nlinarith only [gap, squaring]

theorem sprintChord_actual_diagonal (radius ceiling : ℝ) :
    (∑ m ∈ sprintChordSquareSupport radius ceiling,
      sprintChordSquareFactor m * sprintChordSquareCoefficient radius m ^ 2) =
      sprintChordSquareNormalizer radius ceiling -
        (1 / radius) * ∑ m ∈ sprintChordSquareSupport radius ceiling,
          (1 - sprintChordSquareFactor m * (1 / radius)) := by
  unfold sprintChordSquareCoefficient sprintChordSquareNormalizer
  apply sprintChord_diagonal_eq
  intro m hm
  exact (sprintChordSquareFactor_pos (Finset.mem_filter.mp hm).2.2.1).ne'

/-- Convert the complete character error to a fraction of the Selberg
diagonal deduction using the actual radius. The head has mass at most four
times its principal coefficient; the latter is at least 3/8. -/
theorem sprintChord_absorption_bound {length mass base logMoment : ℝ} {mark : ℕ}
    (lengthPositive : 0 < length) (markLarge : 1 < mark)
    (massNonnegative : 0 ≤ mass) (baseNonnegative : 0 ≤ base) (momentNonnegative : 0 ≤ logMoment) :
    let radius := ordinaryMarkedSquareRadius length mark
    (3 / 2 : ℝ) * exp (length / 2) * mass * (mass * base + 2 * logMoment) ≤
      (3 / 8 : ℝ) * (exp length / 6 / ((mark : ℝ) - 1)) * (mass / radius) *
        (24 * ((146 / 100 : ℝ) ^ 2 / length) * (mass / radius * base + 2 * (logMoment / radius))) := by
  dsimp only
  let radius := ordinaryMarkedSquareRadius length mark
  have markPositive : 0 < mark := (by decide : 0 < 1).trans markLarge
  have markRealPositive : (0 : ℝ) < mark := Nat.cast_pos.mpr markPositive
  have markerDenominator : 0 < (mark : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast markLarge)
  have radiusPositive : 0 < radius := by
    unfold radius ordinaryMarkedSquareRadius
    exact div_pos (mul_pos (by norm_num) (exp_pos _)) (sqrt_pos.mpr (mul_pos lengthPositive markRealPositive))
  have factor := sprintChordRadius_square lengthPositive markPositive
  change (mark : ℝ) * radius ^ 2 = (146 / 100 : ℝ) ^ 2 * exp (length / 2) / length at factor
  have factorRearranged : (146 / 100 : ℝ) ^ 2 / length = (mark : ℝ) * radius ^ 2 / exp (length / 2) := by
    apply (eq_div_iff (exp_pos _).ne').mpr
    rw [factor]
    ring
  have expSquare : exp length = exp (length / 2) ^ 2 := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have ratio : 1 ≤ (mark : ℝ) / ((mark : ℝ) - 1) :=
    (le_div_iff₀ markerDenominator).mpr (by linarith)
  have chargeNonnegative : 0 ≤ (3 / 2 : ℝ) * exp (length / 2) * mass * (mass * base + 2 * logMoment) := by
    positivity
  change (3 / 2 : ℝ) * exp (length / 2) * mass * (mass * base + 2 * logMoment) ≤
    (3 / 8 : ℝ) * (exp length / 6 / ((mark : ℝ) - 1)) * (mass / radius) *
      (24 * ((146 / 100 : ℝ) ^ 2 / length) * (mass / radius * base + 2 * (logMoment / radius)))
  calc
    _ ≤ ((mark : ℝ) / ((mark : ℝ) - 1)) *
        ((3 / 2 : ℝ) * exp (length / 2) * mass * (mass * base + 2 * logMoment)) :=
      le_mul_of_one_le_left chargeNonnegative ratio
    _ = _ := by
      rw [expSquare, factorRearranged]
      field_simp [markerDenominator.ne', radiusPositive.ne', (exp_pos _).ne'] <;> ring

#print axioms sprintChordRadius_square
#print axioms sprintChord_radius_log_mark
#print axioms sprintChord_square_conductor_cutoff
#print axioms sprintChordChordRange_radius_le_cutoff
#print axioms sprintChord_actual_diagonal
#print axioms sprintChord_absorption_bound

end

end UnifiedSievePilot
