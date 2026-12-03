import SprintTailOrdinarySquareGeometry
import SprintTailBaseVolumeMertens

namespace UnifiedSievePilot

open Real Finset ChenSections

noncomputable section

/-- The prime-power restoration in an individual late marked column
costs less than one millionth of its reciprocal mark scale. -/
theorem sprintTailOrdinaryHigh_restoreSmall [GeneralizedRiemannHypothesis] {N mark : ℕ}
    (tail : 280 ≤ log (N : ℝ)) (member : mark ∈ ordinaryPrunedHighMarkIndices N) :
    let length := log (N : ℝ)
    let radius := ordinaryMarkedSquareRadius length mark
    (radius + 1) * (length / 4) ≤ 0.000001 * (1 / ((mark : ℝ) - 1)) * sieveScale N := by
  intro length radius
  have lengthPositive : 0 < length := by dsimp [length]; linarith only [tail]
  have NPositive : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at tail)
  have markHigh := lt_of_not_ge (mem_filter.mp member).2
  have markInfo := (mem_filter.mp (mem_filter.mp member).1).2
  have markPrime := markInfo.1
  have markOne : (1 : ℝ) < mark := by exact_mod_cast markPrime.one_lt
  have markDenominator := sub_pos.mpr markOne
  have geometry := sprintTailOrdinarySquareRadius_geometry tail markHigh.le markInfo.2.2
  rw [← sprintTailOrdinarySquareRadius_eq lengthPositive markPrime.pos] at geometry
  have radiusPositive : 0 < radius := (by norm_num : (0 : ℝ) < 835).trans geometry.1
  have radiusBound : radius + 1 ≤ 2 * exp (0.119 * length) := by
    have one := one_le_exp_iff.mpr (show 0 ≤ 0.119 * length by positivity)
    linarith only [one, geometry.2.1]
  have combined : (radius + 1) * ((mark : ℝ) - 1) ≤ 2 * exp (length / 2) := by
    calc
      _ ≤ 2 * exp (0.119 * length) * exp ((65 / 192) * length) :=
        mul_le_mul radiusBound (le_trans (sub_le_self _ zero_le_one) markInfo.2.2)
          markDenominator.le (by positivity)
      _ = 2 * exp ((0.119 + 65 / 192) * length) := by rw [mul_assoc, ← exp_add]; congr 2; ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left (exp_le_exp.mpr _) (by norm_num)
        linarith only [lengthPositive]
  have series := Real.sum_le_exp_of_nonneg (x := length / 2) (by positivity) 9
  norm_num [Finset.sum_range_succ, Nat.factorial] at series
  have eighth : length ^ 8 / (256 * 40320) ≤ exp (length / 2) := by
    nlinarith only [series, lengthPositive.le, sq_nonneg length,
      pow_nonneg lengthPositive.le 3, pow_nonneg lengthPositive.le 4, pow_nonneg lengthPositive.le 5,
      pow_nonneg lengthPositive.le 6, pow_nonneg lengthPositive.le 7]
  have growth : (280 : ℝ)^6 * length^2 ≤ length^8 := by
    have order := pow_le_pow_left₀ (show (0 : ℝ) ≤ 280 by norm_num) tail 6
    change (280 : ℝ)^6 ≤ length^6 at order
    nlinarith only [mul_le_mul_of_nonneg_right order (sq_nonneg length)]
  have small : length^2 / 2 ≤ (0.000001 * (0.70 / (6 * (3 / 32))) : ℝ) * exp (length / 2) := by
    nlinarith only [eighth, growth, sq_nonneg length]
  have expN : exp (length / 2) * exp (length / 2) = (N : ℝ) := by
    rw [← exp_add, show length / 2 + length / 2 = length by ring]
    exact exp_log (Nat.cast_pos.mpr NPositive)
  rw [show (0.000001 : ℝ) * (1 / ((mark : ℝ) - 1)) * sieveScale N =
      0.000001 * sieveScale N / ((mark : ℝ) - 1) by ring]
  apply (le_div_iff₀ markDenominator).mpr
  have scale := sprintTailBase_volumeLowerMertens_GRH tail
  calc
    _ ≤ exp (length / 2) * length / 2 := by
      have scaled := mul_le_mul_of_nonneg_left combined lengthPositive.le
      linarith only [scaled]
    _ ≤ (0.000001 : ℝ) * (((N : ℝ) / 6) * (0.70 / ((3 / 32) * length))) := by
      apply (mul_le_mul_iff_of_pos_right lengthPositive).mp
      have scaled := mul_le_mul_of_nonneg_left small (exp_pos (length / 2)).le
      have right : (0.000001 : ℝ) * (((N : ℝ) / 6) * (0.70 / ((3 / 32) * length))) * length =
          (0.000001 * (0.70 / (6 * (3 / 32))) : ℝ) * N := by
        field_simp [lengthPositive.ne'] <;> ring
      rw [right]
      calc
        _ = exp (length / 2) * (length^2 / 2) := by ring
        _ ≤ _ := scaled.trans_eq (by rw [mul_left_comm, expN])
    _ ≤ (0.000001 : ℝ) * sieveScale N := mul_le_mul_of_nonneg_left scale (by norm_num)

#print axioms sprintTailOrdinaryHigh_restoreSmall

end

end UnifiedSievePilot
