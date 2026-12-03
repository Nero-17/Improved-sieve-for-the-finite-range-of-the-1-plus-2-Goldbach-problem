import SprintTailOrdinarySquareGeometry
import SprintCentralVolumeCertified
import SprintCentralOrdinarySquareRadius
import SprintTailBaseVolumeTransfer

namespace UnifiedSievePilot

open Real Finset ChenSections

noncomputable section

/-- The prime-power restoration in an individual late marked column
costs less than one millionth of its reciprocal mark scale. -/
theorem sprintCentralOrdinaryHigh_restoreSmall [GeneralizedRiemannHypothesis] {N mark : ℕ}
    (lengthLower : 90 ≤ log (N : ℝ)) (member : mark ∈ ordinaryPrunedHighMarkIndices N) :
    let length := log (N : ℝ)
    let radius := ordinaryMarkedSquareRadius length mark
    (radius + 1) * (length / 4) ≤ 0.000001 * (1 / ((mark : ℝ) - 1)) * sieveScale N := by
  intro length radius
  have lengthPositive : 0 < length := by dsimp [length]; linarith only [lengthLower]
  have NPositive : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at lengthLower)
  have markHigh := lt_of_not_ge (mem_filter.mp member).2
  have markInfo := (mem_filter.mp (mem_filter.mp member).1).2
  have markPrime := markInfo.1
  have markOne : (1 : ℝ) < mark := by exact_mod_cast markPrime.one_lt
  have markDenominator := sub_pos.mpr markOne
  have geometry := sprintCentralOrdinarySquareRadius_geometry lengthLower markHigh.le markInfo.2.2
  rw [← sprintTailOrdinarySquareRadius_eq lengthPositive markPrime.pos] at geometry
  have radiusPositive : 0 < radius := (by norm_num : (0 : ℝ) < 200).trans geometry.1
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
  have series := Real.sum_le_exp_of_nonneg (x := length / 2) (by positivity) 11
  norm_num [Finset.sum_range_succ, Nat.factorial] at series
  have tenth : length ^ 10 / 3715891200 ≤ exp (length / 2) := by
    nlinarith only [series, lengthPositive.le, sq_nonneg length, pow_nonneg lengthPositive.le 3,
      pow_nonneg lengthPositive.le 4, pow_nonneg lengthPositive.le 5, pow_nonneg lengthPositive.le 6,
      pow_nonneg lengthPositive.le 7, pow_nonneg lengthPositive.le 8, pow_nonneg lengthPositive.le 9]
  have growth : (90 : ℝ)^8 * length^2 ≤ length^10 := by
    have order := pow_le_pow_left₀ (show (0 : ℝ) ≤ 90 by norm_num) lengthLower 8
    change (90 : ℝ)^8 ≤ length^8 at order
    nlinarith only [mul_le_mul_of_nonneg_right order (sq_nonneg length)]
  have small : length^2 / 2 ≤ (0.000001 * (0.70 / (6 * (3 / 32))) : ℝ) * exp (length / 2) := by
    nlinarith only [tenth, growth, sq_nonneg length]
  have expN : exp (length / 2) * exp (length / 2) = (N : ℝ) := by
    rw [← exp_add, show length / 2 + length / 2 = length by ring]
    exact exp_log (Nat.cast_pos.mpr NPositive)
  rw [show (0.000001 : ℝ) * (1 / ((mark : ℝ) - 1)) * sieveScale N =
      0.000001 * sieveScale N / ((mark : ℝ) - 1) by ring]
  apply (le_div_iff₀ markDenominator).mpr
  have scale : (N : ℝ) / 6 * (0.70 / ((3 / 32) * length)) ≤ sieveScale N := by
    let cutoff := exp ((3 / 32) * length)
    have support : (Icc 3 ⌊cutoff⌋₊).filter Nat.Prime = centralVolumePrimesBefore cutoff := by
      ext p
      unfold centralVolumePrimesBefore
      simp only [mem_filter, mem_Icc, mem_range]
      constructor
      · rintro ⟨⟨pLarge, pFloor⟩, property⟩
        have below : (p : ℝ) ≤ cutoff := (Nat.le_floor_iff (exp_pos _).le).1 pFloor
        have strict : (p : ℝ) < cutoff :=
          lt_of_le_of_ne below (Ne.symm (ordinaryPrimeCutoff_ne_prime NPositive property))
        exact ⟨(Nat.lt_ceil.mpr strict).trans (Nat.lt_succ_self _), by omega, property, strict⟩
      · rintro ⟨_, pLarge, property, strict⟩
        exact ⟨⟨by omega, (Nat.le_floor_iff (exp_pos _).le).2 strict.le⟩, property⟩
    apply sprintTailBase_volume_from_closedProduct lengthPositive
    change (0.70 : ℝ) ≤ (3 / 32) * length *
      ∏ p ∈ (Icc 3 ⌊cutoff⌋₊).filter Nat.Prime, (1 - 1 / ((p : ℝ) - 1))
    rw [support]
    change (0.70 : ℝ) ≤ (3 / 32) * length * ordinaryPrimeVolumeBefore cutoff
    have cutoffBound := sprintCentralVolume_cutoff lengthLower
    change (25.2 : ℝ) / length ≤ ordinaryPrimeVolumeBefore cutoff / (5 / 16) at cutoffBound
    have payment := (div_le_iff₀ lengthPositive).1 cutoffBound
    have normalized := mul_le_mul_of_nonneg_left payment (by norm_num : (0 : ℝ) ≤ (5 / 16) * (3 / 32))
    calc
      _ ≤ ((5 / 16) * (3 / 32)) * 25.2 := by norm_num
      _ ≤ _ := normalized.trans_eq (by ring)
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

#print axioms sprintCentralOrdinaryHigh_restoreSmall

end
end UnifiedSievePilot
