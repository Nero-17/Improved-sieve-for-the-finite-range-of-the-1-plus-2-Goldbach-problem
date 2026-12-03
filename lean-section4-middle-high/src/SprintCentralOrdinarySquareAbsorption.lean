import SprintChordSquare

namespace UnifiedSievePilot

open Finset Real
open scoped Classical

noncomputable section

/-- The analytic secondary term is paid by the sixteenth saved in the
primitive estimate, even when the pruning set contains the full radius. -/
theorem sprintCentralOrdinarySquare_secondary {N : ℕ} (lengthLower : 90 ≤ log (N : ℝ))
    (bases : Finset ℕ) (basesBound : (bases.card : ℝ) ≤ exp (0.119 * log (N : ℝ)) + 515) :
    2 + (4 / 5 : ℝ) * (log (N : ℝ)) ^ 2 + (bases.card : ℝ) * log (N : ℝ) / 4 ≤
      sqrt (N : ℝ) / 16 := by
  let length := log (N : ℝ)
  have lengthPositive : 0 < length := by dsimp [length]; linarith only [lengthLower]
  have NPositive : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at lengthLower)
  have squareRoot : sqrt (N : ℝ) = exp (length / 2) := by
    rw [sqrt_eq_rpow, rpow_def_of_pos (Nat.cast_pos.mpr NPositive)]
    congr 1
    unfold length
    ring
  have sixth := Real.sum_le_exp_of_nonneg (x := length / 2) (by positivity) 7
  norm_num [Finset.sum_range_succ, Nat.factorial] at sixth
  have sixthBound : length ^ 6 / 46080 ≤ exp (length / 2) := by
    nlinarith only [sixth, lengthPositive.le, sq_nonneg length, pow_nonneg lengthPositive.le 3,
      pow_nonneg lengthPositive.le 4, pow_nonneg lengthPositive.le 5]
  have powerBound : (90 : ℝ)^4 * length ^ 2 ≤ length ^ 6 := by
    have fourthLower := pow_le_pow_left₀ (show (0 : ℝ) ≤ 90 by norm_num) lengthLower 4
    nlinarith only [mul_le_mul_of_nonneg_right fourthLower (sq_nonneg length)]
  have linearBound : 90 * length ≤ length ^ 2 := by
    change 90 ≤ length at lengthLower
    nlinarith only [mul_le_mul_of_nonneg_right lengthLower lengthPositive.le]
  have polynomial : 2 + (4 / 5 : ℝ) * length ^ 2 + 515 * length / 4 ≤ exp (length / 2) / 32 := by
    change 90 ≤ length at lengthLower
    nlinarith only [sixthBound, powerBound, linearBound, lengthLower]
  have second := Real.sum_le_exp_of_nonneg (x := 0.381 * length) (by positivity) 4
  norm_num [Finset.sum_range_succ, Nat.factorial] at second
  have cubic : 90 ^ 2 * length ≤ length ^ 3 := by
    have lowerSquare := pow_le_pow_left₀ (show (0 : ℝ) ≤ 90 by norm_num) lengthLower 2
    nlinarith only [mul_le_mul_of_nonneg_right lowerSquare lengthPositive.le]
  have factor : 8 * length ≤ exp (0.381 * length) := by
    nlinarith only [second, cubic, lengthPositive.le, sq_nonneg length]
  have exponential : exp (0.119 * length) * length / 4 ≤ exp (length / 2) / 32 := by
    have scaled := mul_le_mul_of_nonneg_left factor (exp_pos (0.119 * length)).le
    rw [← exp_add, show 0.119 * length + 0.381 * length = length / 2 by ring] at scaled
    linarith only [scaled]
  have counted := mul_le_mul_of_nonneg_right basesBound lengthPositive.le
  rw [squareRoot]
  change _ ≤ exp (length / 2) / 16
  nlinarith only [polynomial, exponential, counted]

/-- The exact logarithmic conductor factor after the marked radius is
substituted. The 3 and 5 head leaves a further factor of one half. -/
theorem sprintCentralOrdinarySquare_log_budget {length : ℝ} {mark : ℕ}
    (lengthLower : 90 ≤ length) (markPositive : 0 < mark) :
    log (mark : ℝ) + log 15 / 2 + 2 * log (ordinaryMarkedSquareRadius length mark) ≤ length / 2 := by
  have lengthPositive : 0 < length := by linarith only [lengthLower]
  have markRealPositive : (0 : ℝ) < mark := Nat.cast_pos.mpr markPositive
  have logRadius : log (ordinaryMarkedSquareRadius length mark) =
      log 1.46 + length / 4 - (log length + log (mark : ℝ)) / 2 := by
    unfold ordinaryMarkedSquareRadius
    rw [log_div (by positivity) (sqrt_pos.mpr (mul_pos lengthPositive markRealPositive)).ne',
      log_mul (by norm_num) (exp_pos _).ne', log_exp, log_sqrt (mul_nonneg lengthPositive.le markRealPositive.le),
      log_mul lengthPositive.ne' markRealPositive.ne']
    norm_num
  have head : log (15 : ℝ) / 2 ≤ log 4 := by
    have compare := log_le_log (show (0 : ℝ) < 15 by norm_num) (show (15 : ℝ) ≤ 4 ^ (2 : ℕ) by norm_num)
    rw [log_pow] at compare
    norm_num at compare
    linarith only [compare]
  have factor : 2 * log (1.46 : ℝ) ≤ log 3 := by
    have compare := log_le_log (show (0 : ℝ) < 1.46 ^ (2 : ℕ) by norm_num)
      (show (1.46 : ℝ) ^ (2 : ℕ) ≤ 3 by norm_num)
    simpa only [log_pow, Nat.cast_ofNat] using compare
  have lengthLog : log (4 : ℝ) + log 3 ≤ log length := by
    rw [← log_mul (by norm_num) (by norm_num : (3 : ℝ) ≠ 0)]
    exact log_le_log (by norm_num) (by linarith only [lengthLower])
  linarith only [logRadius, head, factor, lengthLog]

set_option maxHeartbeats 1000000 in
/-- The manuscript's squarefree wheel upper bound for the first moment
absorbs the large-height conductor charge, retaining a positive diagonal. -/
theorem sprintCentralOrdinarySquare_absorption {length : ℝ} {mark : ℕ}
    (lengthLower : 90 ≤ length) (markPositive : 0 < mark)
    (massBound : let radius := ordinaryMarkedSquareRadius length mark
      let support := sprintChordSquareSupport radius (exp ((3 / 32) * length))
      (∑ m ∈ support, sprintChordSquareCoefficient radius m * sprintChordSquareFactor m) / radius ≤ 0.150175) :
    let radius := ordinaryMarkedSquareRadius length mark
    let support := sprintChordSquareSupport radius (exp ((3 / 32) * length))
    let mass := ∑ m ∈ support, sprintChordSquareCoefficient radius m * sprintChordSquareFactor m
    let logMoment := ∑ m ∈ support, sprintChordSquareCoefficient radius m * sprintChordSquareFactor m * log (m : ℝ)
    24 * ((146 / 100 : ℝ) ^ 2 / length) * (50 / 193) *
      (mass / radius * (log (mark : ℝ) + log 15 / 2) + 2 * (logMoment / radius)) ≤ 1 - 0.004 := by
  intro radius support mass logMoment
  have lengthPositive : 0 < length := by linarith only [lengthLower]
  have radiusPositive : 0 < radius := by dsimp [radius, ordinaryMarkedSquareRadius]; positivity
  have pointNonnegative (m : ℕ) (member : m ∈ support) :
      0 ≤ sprintChordSquareCoefficient radius m * sprintChordSquareFactor m :=
    mul_nonneg (sprintChordSquareCoefficient_nonneg radiusPositive member)
      (sprintChordSquareFactor_pos (mem_filter.mp member).2.2.1).le
  have massNonnegative : 0 ≤ mass := sum_nonneg pointNonnegative
  have momentBound : logMoment ≤ mass * log radius := by
    unfold logMoment mass
    rw [sum_mul]
    apply sum_le_sum
    intro m member
    have data := mem_filter.mp member
    have mPositive : 0 < m := Nat.pos_of_ne_zero data.2.1.ne_zero
    have entry : (m : ℝ) ≤ radius := (Nat.le_floor_iff radiusPositive.le).mp
      (Nat.le_of_lt_succ (mem_range.mp data.1))
    exact mul_le_mul_of_nonneg_left (log_le_log (Nat.cast_pos.mpr mPositive) entry) (pointNonnegative m member)
  have first : mass / radius * (log (mark : ℝ) + log 15 / 2) + 2 * (logMoment / radius) ≤
      (0.150175 : ℝ) * (length / 2) := by
    have momentDiv : logMoment / radius ≤ mass * log radius / radius :=
      div_le_div_of_nonneg_right momentBound radiusPositive.le
    have doubled : 2 * (logMoment / radius) ≤ 2 * (mass * log radius / radius) :=
      mul_le_mul_of_nonneg_left momentDiv (by norm_num)
    calc
      _ ≤ mass / radius * (log (mark : ℝ) + log 15 / 2) + 2 * (mass * log radius / radius) :=
        add_le_add_right doubled _
      _ = mass / radius * (log (mark : ℝ) + log 15 / 2 + 2 * log radius) := by ring
      _ ≤ mass / radius * (length / 2) := mul_le_mul_of_nonneg_left
        (sprintCentralOrdinarySquare_log_budget lengthLower markPositive) (div_nonneg massNonnegative radiusPositive.le)
      _ ≤ _ := mul_le_mul_of_nonneg_right massBound (by positivity)
  calc
    _ ≤ 24 * ((146 / 100 : ℝ) ^ 2 / length) * (50 / 193) * (0.150175 * (length / 2)) :=
      mul_le_mul_of_nonneg_left first (by positivity)
    _ = (24 * (146 / 100 : ℝ) ^ 2 * (50 / 193) * 0.150175) / 2 := by
      field_simp [lengthPositive.ne']
    _ ≤ _ := by norm_num

#print axioms sprintCentralOrdinarySquare_absorption
#print axioms sprintCentralOrdinarySquare_secondary

end

end UnifiedSievePilot
