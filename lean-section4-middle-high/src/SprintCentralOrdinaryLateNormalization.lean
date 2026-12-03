import SprintCentralOrdinaryEulerVolume
import SprintCentralOrdinaryLateEnvelopeFinal
import SprintCentralActualAPJoin
import SprintTailTerminalScale

namespace UnifiedSievePilot

open Real Finset ChenSections

noncomputable section

/-- The true full Euler product is a lower bound for the sieve scale after
prime divisors of the number are excluded. -/
theorem centralOrdinaryLate_scale_lower [GeneralizedRiemannHypothesis] {N : ℕ}
    (lower : 108 ≤ log (N : ℝ)) :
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
  have denominatorPositive : 0 < (3 / 32 : ℝ) * log (N : ℝ) := by positivity
  apply (div_le_iff₀ denominatorPositive).mp
  exact (div_le_div_of_nonneg_right (by norm_num : (0.7397 : ℝ) ≤ 0.7403) denominatorPositive.le).trans
    (centralOrdinary_markedVolume_ge_7403 lower)

def centralOrdinaryLateMass (length : ℝ) : ℝ :=
  let active := decide (134 ≤ length)
  (CentralLateAPExpression.groupCost active 0).evaluate length +
    (CentralLateAPExpression.groupCost active 1).evaluate length +
    (CentralLateAPExpression.groupCost active 2).evaluate length +
    CentralLateAPExpression.tailCost.evaluate length + CentralLateAPExpression.singletonCost.evaluate length

def centralOrdinaryLateEffective : ℝ := (19 / 40) / 0.998529

def centralOrdinaryLateMain (N : ℕ) (mass : ℝ) : ℝ :=
  (5 / 2 : ℝ) * sqrt (N : ℝ) * ((50 / 193) * centralOrdinaryLateEffective * log (N : ℝ)) *
    exp (centralOrdinaryLateEffective * log (N : ℝ)) * mass

def centralOrdinaryLateCoefficient (length : ℝ) : ℝ :=
  ((15 * (3 / 32) / 0.7397) * (50 / 193) * centralOrdinaryLateEffective * exp (-0.0756)) *
    length ^ 3 * exp (-(1 / 2 - centralOrdinaryLateEffective - 0.0007) * length)

set_option maxHeartbeats 1600000 in
theorem centralOrdinaryLateAPEnvelope_eq (length : ℝ) :
    centralOrdinaryLateAPEnvelope length = centralOrdinaryLateCoefficient length * centralOrdinaryLateMass length + 0.004 := by
  have evaluated (active : Bool) : (CentralLateAPExpression.weightedCost active).evaluate length =
      centralOrdinaryLateCoefficient length *
        ((CentralLateAPExpression.groupCost active 0).evaluate length +
          (CentralLateAPExpression.groupCost active 1).evaluate length +
          (CentralLateAPExpression.groupCost active 2).evaluate length +
          CentralLateAPExpression.tailCost.evaluate length + CentralLateAPExpression.singletonCost.evaluate length) + 0.004 := by
    let total := (CentralLateAPExpression.groupCost active 0).evaluate length +
      (CentralLateAPExpression.groupCost active 1).evaluate length +
      (CentralLateAPExpression.groupCost active 2).evaluate length +
      CentralLateAPExpression.tailCost.evaluate length + CentralLateAPExpression.singletonCost.evaluate length
    let fraction (value : ℚ) : ℝ := value
    change ((fraction 15 * fraction (3 / 32) / fraction 0.7397) *
        fraction (50 / 193) * fraction (0.475 / 0.998529) * exp (fraction (-0.0756))) *
      length ^ 3 * exp (-((fraction 0.5 + -(fraction (0.475 / 0.998529)) +
        -(fraction 0.0007)) * length)) * total + fraction 0.004 =
      centralOrdinaryLateCoefficient length * total + 0.004
    dsimp only [fraction]
    push_cast
    norm_num [centralOrdinaryLateCoefficient, centralOrdinaryLateEffective, sub_eq_add_neg]
  unfold centralOrdinaryLateAPEnvelope centralOrdinaryLateMass
  split_ifs with before
  · rw [decide_eq_false_iff_not.mpr (not_le.mpr before)]
    exact evaluated false
  · rw [decide_eq_true_eq.mpr (le_of_not_gt before)]
    exact evaluated true

theorem centralOrdinaryLateMain_normalized_le [GeneralizedRiemannHypothesis] {N : ℕ} {mass : ℝ}
    (lower : 108 ≤ log (N : ℝ)) (nonnegative : 0 ≤ mass) :
    log (N : ℝ) * exp (0.0007 * (log (N : ℝ) - 108)) * (centralOrdinaryLateMain N mass / sieveScale N) ≤
      centralOrdinaryLateCoefficient (log (N : ℝ)) * mass := by
  let length := log (N : ℝ)
  let effective := centralOrdinaryLateEffective
  let denominator := ((N : ℝ) / 6) * (0.7397 / ((3 / 32) * length))
  have numberPositive : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at lower)
  have castPositive : (0 : ℝ) < N := Nat.cast_pos.mpr numberPositive
  have lengthPositive : 0 < length := by linarith only [lower]
  have effectivePositive : 0 < effective := by norm_num [effective, centralOrdinaryLateEffective]
  have denomPositive : 0 < denominator := by unfold denominator; positivity
  have mainNonnegative : 0 ≤ centralOrdinaryLateMain N mass := by
    unfold centralOrdinaryLateMain
    change 0 ≤ (5 / 2 : ℝ) * sqrt (N : ℝ) * ((50 / 193) * effective * length) * exp (effective * length) * mass
    positivity
  have normalized := div_le_div_of_nonneg_left mainNonnegative denomPositive (centralOrdinaryLate_scale_lower lower)
  refine (mul_le_mul_of_nonneg_left normalized (by positivity)).trans_eq ?_
  have sqrtEq : sqrt (N : ℝ) = exp (length / 2) := by
    rw [← log_sqrt castPositive.le, exp_log (sqrt_pos.mpr castPositive)]
  have numberEq : exp length = (N : ℝ) := exp_log castPositive
  have exponential :
      exp (0.0007 * (length - 108)) * exp (length / 2) * exp (effective * length) / exp length =
        exp (-0.0756) * exp (-(1 / 2 - effective - 0.0007) * length) := by
    rw [← exp_add, ← exp_add, ← exp_sub, ← exp_add]
    congr 1
    ring
  unfold centralOrdinaryLateMain denominator centralOrdinaryLateCoefficient
  rw [sqrtEq, ← numberEq]
  simp only [log_exp]
  change length * exp (0.0007 * (length - 108)) *
      ((5 / 2 : ℝ) * exp (length / 2) * ((50 / 193) * effective * length) *
        exp (effective * length) * mass / (exp length / 6 * (0.7397 / ((3 / 32) * length)))) = _
  conv_lhs =>
    rw [show length * exp (0.0007 * (length - 108)) *
        ((5 / 2 : ℝ) * exp (length / 2) * ((50 / 193) * effective * length) *
          exp (effective * length) * mass / (exp length / 6 * (0.7397 / ((3 / 32) * length)))) =
        ((15 * (3 / 32) / 0.7397) * (50 / 193) * effective) * length^3 *
          (exp (0.0007 * (length - 108)) * exp (length / 2) * exp (effective * length) / exp length) * mass by
      field_simp [lengthPositive.ne', (exp_pos length).ne']
      <;> ring]
  rw [exponential]
  ring

/-- A raw absolute error bound in actual sifted units yields the signed
central error bound used by the comparison theorem. -/
theorem centralOrdinaryLate_signed_of_raw [GeneralizedRiemannHypothesis] {N : ℕ} {secondary : ℝ}
    (lower : 108 ≤ log (N : ℝ)) (upper : log (N : ℝ) ≤ 285)
    (massNonnegative : 0 ≤ centralOrdinaryLateMass (log (N : ℝ)))
    (raw : |centralSignedOrdinaryAPError N| ≤ centralOrdinaryLateMain N (centralOrdinaryLateMass (log (N : ℝ))) + secondary)
    (secondaryBound : log (N : ℝ) * exp (0.0007 * (log (N : ℝ) - 108)) *
      (secondary / sieveScale N) ≤ 0.004) :
    -(1.157 * exp (-0.0007 * (log (N : ℝ) - 108)) / log (N : ℝ) * sieveScale N) ≤
      centralSignedOrdinaryAPError N := by
  let length := log (N : ℝ)
  let tilt := length * exp (0.0007 * (length - 108))
  have positive : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at lower)
  have lengthPositive : 0 < length := by linarith only [lower]
  have tiltPositive : 0 < tilt := by unfold tilt; positivity
  have scalePositive := sieveScale_pos positive
  have normalized := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right raw scalePositive.le) tiltPositive.le
  rw [add_div, mul_add] at normalized
  have main := centralOrdinaryLateMain_normalized_le lower massNonnegative
  have envelope := centralOrdinaryLateAPEnvelope_le lower upper
  rw [centralOrdinaryLateAPEnvelope_eq] at envelope
  have secondaryNormalized : tilt * (secondary / sieveScale N) ≤ 0.004 := secondaryBound
  have weighted : tilt * (|centralSignedOrdinaryAPError N| / sieveScale N) ≤ 1.157 :=
    normalized.trans ((add_le_add main secondaryNormalized).trans envelope)
  rw [← mul_div_assoc] at weighted
  have bound : |centralSignedOrdinaryAPError N| ≤ 1.157 * sieveScale N / tilt := by
    apply (le_div_iff₀ tiltPositive).mpr
    rw [mul_comm]
    exact (div_le_iff₀ scalePositive).mp weighted
  have identity : (1.157 : ℝ) * sieveScale N / tilt =
      1.157 * exp (-0.0007 * (length - 108)) / length * sieveScale N := by
    unfold tilt
    rw [show -0.0007 * (length - 108) = -(0.0007 * (length - 108)) by ring, exp_neg]
    field_simp [lengthPositive.ne', (exp_pos (0.0007 * (length - 108))).ne']
    <;> ring
  rw [identity] at bound
  exact (abs_le.mp bound).1

#print axioms centralOrdinaryLate_scale_lower
#print axioms centralOrdinaryLateMain_normalized_le
#print axioms centralOrdinaryLate_signed_of_raw

end

end UnifiedSievePilot
