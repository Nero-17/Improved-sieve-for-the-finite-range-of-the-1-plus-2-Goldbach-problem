import SprintCentralOrdinaryEarlyNormalization
import SprintCentralOrdinaryEarlyEnvelope
import SprintCentralOrdinaryLabelVolume
import SprintTailTerminalScale
import Batteries.Tactic.OpenPrivate

namespace UnifiedSievePilot

open Finset Real

open private centralEarly_conductorDiscount_lower from SprintCentralOrdinaryEarlyNormalization

noncomputable section

theorem centralOrdinaryEarly_scale_lower {N : ℕ}
    (lower : 90 ≤ log (N : ℝ)) (upper : log (N : ℝ) ≤ 108) :
    ((N : ℝ) / 6) * (0.7397 / ((3 / 32) * log (N : ℝ))) ≤ sieveScale N := by
  let cutoff := exp ((3 / 32) * log (N : ℝ))
  have positive : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at lower)
  have lengthPositive : 0 < log (N : ℝ) := by linarith only [lower]
  have support : (Icc 3 ⌊cutoff⌋₊).filter Nat.Prime =
      (range (⌊cutoff⌋₊ + 1)).filter (fun p : ℕ => 2 < p ∧ p.Prime) := by
    ext p
    simp only [mem_filter, mem_Icc, mem_range, Nat.lt_succ_iff]
    constructor
    · rintro ⟨⟨large, below⟩, prime⟩
      exact ⟨below, by omega, prime⟩
    · rintro ⟨below, large, prime⟩
      exact ⟨⟨by omega, below⟩, prime⟩
  have closed : (∏ p ∈ (Icc 3 ⌊cutoff⌋₊).filter Nat.Prime, (1 - 1 / ((p : ℝ) - 1))) =
      ordinaryPrimeVolumeBefore cutoff := by
    rw [sprintTailOrdinaryPrimeVolume_eq_allOdd positive, support] <;> rfl
  apply sprintTailBase_volume_from_closedProduct lengthPositive
  change (0.7397 : ℝ) ≤ (3 / 32) * log (N : ℝ) *
    (∏ p ∈ (Icc 3 ⌊cutoff⌋₊).filter Nat.Prime, (1 - 1 / ((p : ℝ) - 1)))
  rw [closed, mul_comm]
  obtain ⟨cutoffLower, cutoffUpper⟩ := centralOrdinaryLabel_cutoff_bounds lower upper
  have volume := centralOrdinaryLabel_volume cutoffLower (cutoffUpper.trans (by norm_num))
  rw [log_exp] at volume
  exact volume

def centralEarlyAPMainFactor (N : ℕ) : ℝ :=
  (5 / 2 : ℝ) * sqrt (N : ℝ) * centralEarlyConductorDiscount (log (N : ℝ)) *
    exp ((centralEarlyTestedSlope : ℝ) * log (N : ℝ))

theorem centralEarlyAPMainFactor_nonneg {N : ℕ} (lower : 90 ≤ log (N : ℝ)) :
    0 ≤ centralEarlyAPMainFactor N := by
  have discount := centralEarly_conductorDiscount_lower lower
  unfold centralEarlyAPMainFactor
  positivity

theorem centralEarlyAPMainFactor_le {N : ℕ}
    (lower : 90 ≤ log (N : ℝ)) (upper : log (N : ℝ) ≤ 108) :
    centralEarlyAPMainFactor N ≤ 224.585 * sieveScale N := by
  let length := log (N : ℝ)
  let denominator := ((N : ℝ) / 6) * (0.7397 / ((3 / 32) * length))
  have numberPositive : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at lower)
  have castPositive : (0 : ℝ) < N := Nat.cast_pos.mpr numberPositive
  have lengthPositive : 0 < length := by linarith only [lower]
  have denominatorNonnegative : 0 ≤ denominator := by unfold denominator; positivity
  have sqrtEq : sqrt (N : ℝ) = exp (length / 2) := by
    rw [← log_sqrt castPositive.le, exp_log (sqrt_pos.mpr castPositive)]
  have numberEq : exp length = (N : ℝ) := exp_log castPositive
  have expEq : exp length * exp (((centralEarlyTestedSlope : ℝ) - 0.5) * length) =
      exp (length / 2) * exp ((centralEarlyTestedSlope : ℝ) * length) := by
    rw [← exp_add, ← exp_add]
    congr 1
    ring
  calc
    _ = centralEarlyNormalizationRate length * denominator := by
      unfold centralEarlyAPMainFactor
      rw [sqrtEq]
      change (5 / 2 : ℝ) * exp (length / 2) * centralEarlyConductorDiscount length *
          exp ((centralEarlyTestedSlope : ℝ) * length) = _
      calc
        _ = (5 / 2 : ℝ) * centralEarlyConductorDiscount length *
            (exp length * exp (((centralEarlyTestedSlope : ℝ) - 0.5) * length)) := by
          rw [expEq]
          ring
        _ = _ := by
          unfold denominator centralEarlyNormalizationRate
          rw [← numberEq]
          field_simp [lengthPositive.ne']
          <;> ring
    _ ≤ 224.585 * denominator :=
      mul_le_mul_of_nonneg_right (centralEarlyNormalizationRate_le lower) denominatorNonnegative
    _ ≤ _ := mul_le_mul_of_nonneg_left (centralOrdinaryEarly_scale_lower lower upper) (by norm_num)

theorem centralEarlyOrdinaryAPEnvelope_le_chord {length : ℝ} (lower : 90 ≤ length) (upper : length ≤ 108) :
    centralEarlyOrdinaryAPEnvelope length ≤
      0.00908610 + (length - 90) / 18 * (0.01217801 - 0.00908610) := by
  have leftWeight : 0 ≤ (108 - length) / 18 := div_nonneg (sub_nonneg.mpr upper) (by norm_num)
  have rightWeight : 0 ≤ (length - 90) / 18 := div_nonneg (sub_nonneg.mpr lower) (by norm_num)
  have weights : (108 - length) / 18 + (length - 90) / 18 = 1 := by ring
  have convex := centralEarlyOrdinaryAPEnvelope_convex.2
    (show (90 : ℝ) ∈ Set.Icc (90 : ℝ) 108 by norm_num)
    (show (108 : ℝ) ∈ Set.Icc (90 : ℝ) 108 by norm_num) leftWeight rightWeight weights
  simp only [smul_eq_mul] at convex
  rw [show (108 - length) / 18 * 90 + (length - 90) / 18 * 108 = length by ring] at convex
  exact convex.trans ((add_le_add (mul_le_mul_of_nonneg_left centralEarlyOrdinaryAPEnvelope_at90 leftWeight)
    (mul_le_mul_of_nonneg_left centralEarlyOrdinaryAPEnvelope_at108 rightWeight)).trans_eq (by ring))

#print axioms centralOrdinaryEarly_scale_lower
#print axioms centralEarlyAPMainFactor_le
#print axioms centralEarlyOrdinaryAPEnvelope_le_chord

end
end UnifiedSievePilot
