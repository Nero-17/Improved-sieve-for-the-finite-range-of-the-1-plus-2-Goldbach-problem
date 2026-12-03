import SprintCentralOrdinaryEarlyPairEnvelope
import SprintCentralOrdinaryEarlyFrozenMass
import SprintCentralOrdinaryEarlyFrozenPrimeList
import SprintCentralOrdinaryLateEnvelopeCosh
import Batteries.Tactic.OpenPrivate

namespace UnifiedSievePilot

open Real Set ChenSections.LowerRowProof

noncomputable section

open private centralLastMassBound from SprintCentralOrdinaryLastPrimeMass

def centralEarlyRankFiveDensity (prime : ℕ) : ℚ :=
  let residual := centralEarlyTestedSlope * 90 - centralLastPrimeMaxCharge prime
  1.02 / residual * (1 + 1 / (residual - 4)) + 1 / (2 * centralEarlyFrozenCutoff)

def centralEarlyRankFiveChargeAtPrime (length : ℝ) (prime : ℕ) : ℝ :=
  224.585 * centralLastPrimeAveragedMass prime * (centralEarlyRankFiveDensity prime : ℝ) *
    sprintTailCoshRemainder (centralEarlyHarmonicEnvelope length -
      (tailLastPrimeReciprocalPrefix prime : ℝ))

def centralEarlyRankFiveCharge (length : ℝ) : ℝ :=
  ∑ prime ∈ tailLastPrimeFinite, centralEarlyRankFiveChargeAtPrime length prime

private def centralEarlyRankFiveCoefficientValid (prime : ℕ) : Bool :=
  let mass := centralLastMassBound prime
  mass.valid && decide (0 ≤ mass.lo) && decide (0 ≤ centralEarlyRankFiveDensity prime)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem centralEarlyRankFiveCoefficientChecked :
    centralEarlyFrozenPrimes.all centralEarlyRankFiveCoefficientValid = true := by
  decide +kernel

private theorem centralEarlyRankFiveCoefficient_nonnegative {prime : ℕ} (member : prime ∈ tailLastPrimeFinite) :
    0 ≤ 224.585 * centralLastPrimeAveragedMass prime * (centralEarlyRankFiveDensity prime : ℝ) := by
  have present : prime ∈ centralEarlyFrozenPrimes := by
    simpa only [← List.mem_toFinset, centralEarlyFrozenPrimes_eq] using member
  have check := List.all_eq_true.mp centralEarlyRankFiveCoefficientChecked prime present
  simp only [centralEarlyRankFiveCoefficientValid, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at check
  have massNN := ((Rat.cast_nonneg (K := ℝ)).mpr check.2.1).trans
    ((centralLastMassBound prime).sound check.1).1
  exact mul_nonneg (mul_nonneg (by norm_num) massNN) ((Rat.cast_nonneg (K := ℝ)).mpr check.2.2)

theorem centralEarlyRankFiveCharge_convex :
    ConvexOn ℝ (Icc (90 : ℝ) 108) centralEarlyRankFiveCharge := by
  refine ⟨convex_Icc _ _, ?_⟩
  intro x hx y hy a b aNN bNN weights
  simp only [smul_eq_mul]
  unfold centralEarlyRankFiveCharge
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun prime member => ?_
  let baseline : ℝ := centralEarlyHarmonicEnvelope 0 - (tailLastPrimeReciprocalPrefix prime : ℝ)
  have xCoordinate : -x / 94 ∈ Icc (-(108 : ℝ) / 94) (-90 / 94) :=
    ⟨by linarith only [hx.2], by linarith only [hx.1]⟩
  have yCoordinate : -y / 94 ∈ Icc (-(108 : ℝ) / 94) (-90 / 94) :=
    ⟨by linarith only [hy.2], by linarith only [hy.1]⟩
  have bounded := (centralOrdinary_coshDeficit_convex (baseline := baseline)).2
    xCoordinate yCoordinate aNN bNN weights
  simp only [smul_eq_mul] at bounded
  have blend :
      a * (-x / 94) + b * (-y / 94) = -(a * x + b * y) / 94 := by ring
  have affine (height : ℝ) :
      baseline - -height / 94 = centralEarlyHarmonicEnvelope height -
        (tailLastPrimeReciprocalPrefix prime : ℝ) := by
    unfold baseline centralEarlyHarmonicEnvelope
    ring
  rw [blend] at bounded
  simp only [affine] at bounded
  unfold centralEarlyRankFiveChargeAtPrime
  have priced := mul_le_mul_of_nonneg_left bounded (centralEarlyRankFiveCoefficient_nonnegative member)
  nlinarith only [priced]

def centralEarlyRankFiveChargeAtPrimeBound {length : ℝ} (height : Bound length) (prime : ℕ) :
    Bound (centralEarlyRankFiveChargeAtPrime length prime) :=
  let harmonic := (centralEarlyHarmonicEnvelopeBound height).sub
    (Bound.exact (tailLastPrimeReciprocalPrefix prime)).round
  let weight := ((Bound.exact 224.585).mul (centralLastMassBound prime)).mul
    (Bound.exact (centralEarlyRankFiveDensity prime)).round
  (weight.mul (centralLateAPCoshRemainder harmonic.round)).round.transport
    (by unfold centralEarlyRankFiveChargeAtPrime; norm_num)

def centralEarlyRankFiveChargeBound {length : ℝ} (height : Bound length) :
    Bound (centralEarlyRankFiveCharge length) :=
  (centralEarlyPairSumBound (centralEarlyRankFiveChargeAtPrimeBound height) centralEarlyFrozenPrimes).transport
    (centralEarlyFrozenPrimes_sum _)

private def centralEarlyRankFiveCheck {length : ℝ} (height : Bound length) (limit : ℚ) : Bool :=
  (centralEarlyRankFiveChargeBound height).valid &&
    decide ((centralEarlyRankFiveChargeBound height).hi ≤ limit)

private theorem centralEarlyRankFiveCheck_sound {length : ℝ} {height : Bound length} {limit : ℚ}
    (checked : centralEarlyRankFiveCheck height limit = true) :
    centralEarlyRankFiveCharge length ≤ (limit : ℝ) := by
  obtain ⟨valid, upper⟩ := Bool.and_eq_true_iff.mp checked
  exact ((centralEarlyRankFiveChargeBound height).sound valid).2.trans
    ((Rat.cast_le (K := ℝ)).mpr (of_decide_eq_true upper))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem centralEarlyRankFiveCharge_at90 : centralEarlyRankFiveCharge 90 ≤ 0.002320 := by
  simpa only [Rat.cast_ofScientific] using
    (centralEarlyRankFiveCheck_sound (limit := 0.002320)
      (height := (Bound.exact 90).transport (by norm_num)) (by decide +kernel))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem centralEarlyRankFiveCharge_at108 : centralEarlyRankFiveCharge 108 ≤ 0.004758 := by
  simpa only [Rat.cast_ofScientific] using
    (centralEarlyRankFiveCheck_sound (limit := 0.004758)
      (height := (Bound.exact 108).transport (by norm_num)) (by decide +kernel))

#print axioms centralEarlyRankFiveCharge_at90
#print axioms centralEarlyRankFiveCharge_at108
#print axioms centralEarlyRankFiveCharge_convex

end
end UnifiedSievePilot
