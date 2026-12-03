import SprintTailDistributionCoordinates
import SprintTailDistributionMass
import ChenSections.LowerRowProofInterval
import OrdinaryRosser

namespace UnifiedSievePilot

open Finset Real ChenSections.LowerRowProof

noncomputable section

def centralLastPrimeDensity (p : ℕ) : ℚ := 1 / ((p : ℚ) - 1)

def centralLastPrimeMaxCharge (p : ℕ) : ℚ :=
  tailLastPrimeLabel p / (1 - centralLastPrimeDensity p)

/-- The signed optional-child mass times the upper bound for the mean
effective prefix cutoff over the actual last-coordinate draw. -/
def centralLastPrimeAveragedMass (p : ℕ) : ℝ :=
  (tailLastPrimeHarmonicWeight p : ℝ) * exp (-(tailLastPrimeLabel p : ℝ)) *
    (1 - exp (-((tailLastPrimeLabel p * centralLastPrimeDensity p : ℚ) : ℝ))) /
    ((tailLastPrimeLabel p * centralLastPrimeDensity p : ℚ) : ℝ)

private def centralLastExpBound {x : ℝ} (input : Bound x) : Bound (exp x) where
  lo := (ordinaryRationalExp input.lo 32 14).1
  hi := (ordinaryRationalExp input.hi 32 14).2
  valid := input.valid && decide (0 ≤ input.lo) && decide (input.lo ≤ 32) &&
    decide (0 ≤ input.hi) && decide (input.hi ≤ 32)
  sound checked := by
    simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc] at checked
    obtain ⟨valid, loNN, loUpper, hiNN, hiUpper⟩ := checked
    have bounds := input.sound valid
    exact ⟨(ordinaryRationalExp_sound loNN loUpper (by decide) (by decide)).1.trans (exp_le_exp.mpr bounds.1),
      (exp_le_exp.mpr bounds.2).trans (ordinaryRationalExp_sound hiNN hiUpper (by decide) (by decide)).2⟩

private def centralLastMassBound (p : ℕ) : Bound (centralLastPrimeAveragedMass p) :=
  let a := Bound.exact (tailLastPrimeLabel p)
  let b := Bound.exact (tailLastPrimeLabel p * centralLastPrimeDensity p)
  let mass := Bound.exact (tailLastPrimeHarmonicWeight p)
  let expA := (centralLastExpBound a.round).invPos
  let expB := (centralLastExpBound b.round).invPos
  (((mass.mul expA).mul ((Bound.exact 1).sub expB)).divPos b).round.transport (by
    unfold centralLastPrimeAveragedMass
    simp only [Rat.cast_one, exp_neg, one_div])

def centralLastPrimeGroupLeft (group : Fin 3) : ℕ :=
  ![11, 31, 59] group

def centralLastPrimeGroupRight (group : Fin 3) : ℕ :=
  ![29, 53, 251] group

def centralLastPrimeGroup (group : Fin 3) : Finset ℕ :=
  tailLastPrimeFinite.filter fun p =>
    centralLastPrimeGroupLeft group ≤ p ∧ p ≤ centralLastPrimeGroupRight group

def centralLastPrimeGroupWeight (group : Fin 3) : ℚ :=
  ![5 / 12, 0.42, 0.36] group

def centralLastPrimeGroupCap (group : Fin 3) : ℚ :=
  ![0.002097, 0.000533, 0.000474] group

def centralLastPrimeGroupChord (coordinate : ℕ → ℚ) (group : Fin 3) : ℚ :=
  (1 - centralLastPrimeGroupWeight group) * coordinate (centralLastPrimeGroupLeft group) +
    centralLastPrimeGroupWeight group * coordinate (centralLastPrimeGroupRight group)

theorem centralLastPrime_label_eq (prime : ℕ) :
    (tailLastPrimeLabel prime : ℝ) =
      (3 * 0.7397 : ℝ) / (0.9987 * ordinaryPrimeVolumeBefore (prime : ℝ)) := by
  have volume : (tailLastPrimeDensityProduct prime : ℝ) = ordinaryPrimeVolumeBefore (prime : ℝ) := by
    unfold tailLastPrimeDensityProduct ordinaryPrimeVolumeBefore
    push_cast [Rat.cast_prod]
    apply prod_congr
    · ext p
      simp only [mem_filter, mem_range, Nat.ceil_natCast, Nat.cast_lt]
      constructor
      · rintro ⟨below, large, primeProperty⟩
        exact ⟨below.trans (Nat.lt_succ_self _), large, primeProperty, below⟩
      · rintro ⟨_, large, primeProperty, below⟩
        exact ⟨below, large, primeProperty⟩
    · intro p _
      rfl
  unfold tailLastPrimeLabel
  push_cast
  rw [volume]

private def centralLastGroupBound (group : Fin 3) {value : ℕ → ℝ}
    (enclosure : ∀ p, Bound (value p)) : Bound (∑ p ∈ centralLastPrimeGroup group, value p) where
  lo := ∑ p ∈ centralLastPrimeGroup group, (enclosure p).lo
  hi := ∑ p ∈ centralLastPrimeGroup group, (enclosure p).hi
  valid := decide (∀ p ∈ centralLastPrimeGroup group, (enclosure p).valid = true)
  sound checked := by
    have ready := of_decide_eq_true checked
    push_cast [Rat.cast_sum]
    exact ⟨sum_le_sum (fun p member => ((enclosure p).sound (ready p member)).1),
      sum_le_sum (fun p member => ((enclosure p).sound (ready p member)).2)⟩

private def centralLastChargeMoments (group : Fin 3) :=
  centralLastGroupBound group (fun p =>
    (centralLastMassBound p).mul (Bound.exact
      (centralLastPrimeMaxCharge p - centralLastPrimeGroupChord centralLastPrimeMaxCharge group)))

private def centralLastReciprocalMoments (group : Fin 3) :=
  centralLastGroupBound group (fun p =>
    (centralLastMassBound p).mul (Bound.exact
      (centralLastPrimeGroupChord tailLastPrimeReciprocalPrefix group - tailLastPrimeReciprocalPrefix p)))

private def centralLastExpMoments (group : Fin 3) :=
  centralLastGroupBound group (fun p =>
    (centralLastMassBound p).mul (centralLastExpBound (Bound.exact (centralLastPrimeMaxCharge p)).round))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem centralLastGroup_checks : ∀ group : Fin 3,
    (centralLastGroupBound group centralLastMassBound).valid = true ∧
    (centralLastGroupBound group centralLastMassBound).hi ≤ centralLastPrimeGroupCap group ∧
    (centralLastChargeMoments group).valid = true ∧ (centralLastChargeMoments group).hi ≤ 0 ∧
    (centralLastReciprocalMoments group).valid = true ∧ (centralLastReciprocalMoments group).hi ≤ 0 := by
  decide +kernel

/-- Exact directed mass and opposite coordinate means for the three
published last-tested-prime groups. -/
theorem centralLastPrimeGroup_moments (group : Fin 3) :
    (∑ p ∈ centralLastPrimeGroup group, centralLastPrimeAveragedMass p) ≤
      (centralLastPrimeGroupCap group : ℝ) ∧
    (∑ p ∈ centralLastPrimeGroup group, centralLastPrimeAveragedMass p * (centralLastPrimeMaxCharge p : ℝ)) ≤
      (∑ p ∈ centralLastPrimeGroup group, centralLastPrimeAveragedMass p) *
        (centralLastPrimeGroupChord centralLastPrimeMaxCharge group : ℝ) ∧
    (∑ p ∈ centralLastPrimeGroup group, centralLastPrimeAveragedMass p) *
        (centralLastPrimeGroupChord tailLastPrimeReciprocalPrefix group : ℝ) ≤
      (∑ p ∈ centralLastPrimeGroup group, centralLastPrimeAveragedMass p * (tailLastPrimeReciprocalPrefix p : ℝ)) := by
  obtain ⟨massOK, mass, chargeOK, charge, reciprocalOK, reciprocal⟩ := centralLastGroup_checks group
  have chargeBound := ((centralLastChargeMoments group).sound chargeOK).2.trans
    (show ((centralLastChargeMoments group).hi : ℝ) ≤ 0 by exact_mod_cast charge)
  have reciprocalBound := ((centralLastReciprocalMoments group).sound reciprocalOK).2.trans
    (show ((centralLastReciprocalMoments group).hi : ℝ) ≤ 0 by exact_mod_cast reciprocal)
  refine ⟨((centralLastGroupBound group centralLastMassBound).sound massOK).2.trans (Rat.cast_le.mpr mass), ?_, ?_⟩
  · change (∑ p ∈ centralLastPrimeGroup group, centralLastPrimeAveragedMass p *
      ((centralLastPrimeMaxCharge p - centralLastPrimeGroupChord centralLastPrimeMaxCharge group : ℚ) : ℝ)) ≤ 0 at chargeBound
    simp only [Rat.cast_sub, mul_sub, sum_sub_distrib, ← sum_mul] at chargeBound
    linarith only [chargeBound]
  · change (∑ p ∈ centralLastPrimeGroup group, centralLastPrimeAveragedMass p *
      ((centralLastPrimeGroupChord tailLastPrimeReciprocalPrefix group - tailLastPrimeReciprocalPrefix p : ℚ) : ℝ)) ≤ 0 at reciprocalBound
    simp only [Rat.cast_sub, mul_sub, sum_sub_distrib, ← sum_mul] at reciprocalBound
    linarith only [reciprocalBound]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem centralLastExp_checks :
    (centralLastExpMoments 0).valid = true ∧ (centralLastExpMoments 0).hi ≤ 25 ∧
    (centralLastExpMoments 1).valid = true ∧ (centralLastExpMoments 1).hi ≤ 60 := by
  decide +kernel

/-- The first two last-prime groups pay the two larger-mark pair charges. -/
theorem centralLastPrimeGroup_exp_moments :
    (∑ p ∈ centralLastPrimeGroup 0, centralLastPrimeAveragedMass p * exp (centralLastPrimeMaxCharge p : ℝ)) ≤ 25 ∧
    (∑ p ∈ centralLastPrimeGroup 1, centralLastPrimeAveragedMass p * exp (centralLastPrimeMaxCharge p : ℝ)) ≤ 60 := by
  obtain ⟨firstOK, first, secondOK, second⟩ := centralLastExp_checks
  exact ⟨((centralLastExpMoments 0).sound firstOK).2.trans (by exact_mod_cast first),
    ((centralLastExpMoments 1).sound secondOK).2.trans (by exact_mod_cast second)⟩

private theorem centralLastGroup_cover :
    ∀ p : Fin 252,
      p.val ∈ tailLastPrimeFinite ↔
        p.val ∈ centralLastPrimeGroup 0 ∨ p.val ∈ centralLastPrimeGroup 1 ∨ p.val ∈ centralLastPrimeGroup 2 := by
  decide +kernel

private theorem centralLastGroup_set_eq :
    tailLastPrimeFinite = centralLastPrimeGroup 0 ∪ (centralLastPrimeGroup 1 ∪ centralLastPrimeGroup 2) := by
  ext p
  by_cases below : p < 252
  · simpa only [mem_union] using centralLastGroup_cover ⟨p, below⟩
  have absent : p ∉ tailLastPrimeFinite := fun member =>
    below (mem_range.mp (mem_filter.mp member).1)
  simp [centralLastPrimeGroup, absent]

/-- The three averaged groups combine into one coarse coefficient while
preserving the last-coordinate exponential saving. -/
theorem centralLastPrimeAveragedMass_total :
    (∑ p ∈ tailLastPrimeFinite, centralLastPrimeAveragedMass p) ≤ 0.003104 := by
  have firstSeparate : Disjoint (centralLastPrimeGroup 0) (centralLastPrimeGroup 1 ∪ centralLastPrimeGroup 2) := by
    apply disjoint_left.mpr
    intro p first second
    rw [mem_union] at second
    rcases second with earlier | later
    · have firstBound := (mem_filter.mp first).2.2
      have secondBound := (mem_filter.mp earlier).2.1
      change p ≤ 29 at firstBound
      change 31 ≤ p at secondBound
      omega
    · have firstBound := (mem_filter.mp first).2.2
      have secondBound := (mem_filter.mp later).2.1
      change p ≤ 29 at firstBound
      change 59 ≤ p at secondBound
      omega
  have restSeparate : Disjoint (centralLastPrimeGroup 1) (centralLastPrimeGroup 2) := by
    apply disjoint_left.mpr
    intro p first second
    have firstBound := (mem_filter.mp first).2.2
    have secondBound := (mem_filter.mp second).2.1
    change p ≤ 53 at firstBound
    change 59 ≤ p at secondBound
    omega
  rw [centralLastGroup_set_eq, sum_union firstSeparate, sum_union restSeparate]
  have first := (centralLastPrimeGroup_moments 0).1
  have second := (centralLastPrimeGroup_moments 1).1
  have third := (centralLastPrimeGroup_moments 2).1
  change _ ≤ (0.002097 : ℝ) at first
  change _ ≤ (0.000533 : ℝ) at second
  change _ ≤ (0.000474 : ℝ) at third
  linarith only [first, second, third]

#print axioms centralLastPrime_label_eq
#print axioms centralLastPrimeGroup_moments
#print axioms centralLastPrimeGroup_exp_moments
#print axioms centralLastPrimeAveragedMass_total

end
end UnifiedSievePilot
