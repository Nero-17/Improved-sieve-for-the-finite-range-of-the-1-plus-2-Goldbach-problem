import PilotMarkedBandReciprocal

namespace UnifiedSievePilot

private def smallTrialPrimes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113,
    127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271,
    277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457]

private theorem smallTrialPrimes_eq : markedBandPrimes 1 1 457 = smallTrialPrimes := by
  decide +kernel

private theorem mem_smallTrialPrimes {p : ℕ} :
    p ∈ smallTrialPrimes ↔ p.Prime ∧ p ≤ 457 := by
  rw [← smallTrialPrimes_eq, mem_markedBandPrimes]
  constructor
  · rintro ⟨_, _, upper, prime⟩
    exact ⟨prime, upper⟩
  · rintro ⟨prime, upper⟩
    exact ⟨prime.one_lt, prime.one_lt, upper, prime⟩

private def boundedPrimeTrial (number : ℕ) : Bool :=
  decide (2 ≤ number) &&
    smallTrialPrimes.all (fun prime => decide (number < prime * prime ∨ number % prime ≠ 0))

private theorem boundedPrimeTrial_iff {number : ℕ} (small : number.sqrt ≤ 457) :
    boundedPrimeTrial number = true ↔ number.Prime := by
  rw [Nat.prime_def_le_sqrt]
  simp only [boundedPrimeTrial, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  constructor
  · rintro ⟨large, passed⟩
    refine ⟨large, ?_⟩
    intro divisor factorLarge factorSmall divides
    have subfactor := Nat.minFac_dvd divisor
    have factorPrime : divisor.minFac.Prime := Nat.minFac_prime (by omega)
    have factorBelow : divisor.minFac ≤ divisor := Nat.le_of_dvd (by omega) subfactor
    have factorRoot := factorBelow.trans factorSmall
    have quotient := (Nat.mul_le_mul factorRoot factorRoot).trans (Nat.sqrt_le number)
    have inTable := mem_smallTrialPrimes.mpr ⟨factorPrime, factorRoot.trans small⟩
    rcases passed _ inTable with beyond | avoids
    · exact (not_lt_of_ge quotient) beyond
    · exact avoids (Nat.dvd_iff_mod_eq_zero.mp (subfactor.trans divides))
  · rintro ⟨large, passed⟩
    refine ⟨large, ?_⟩
    intro p member
    by_cases beyond : number < p * p
    · exact Or.inl beyond
    · exact Or.inr (fun divides => passed p (mem_smallTrialPrimes.mp member).1.two_le
        (Nat.le_sqrt.mpr (Nat.le_of_not_gt beyond)) (Nat.dvd_iff_mod_eq_zero.mpr divides))

private def acceleratedPrimeTrial (number : ℕ) : Bool :=
  if number.sqrt ≤ 457 then boundedPrimeTrial number
  else decide number.Prime

private theorem acceleratedPrimeTrial_iff (number : ℕ) :
    acceleratedPrimeTrial number = true ↔ number.Prime := by
  by_cases small : number.sqrt ≤ 457
  · simp only [acceleratedPrimeTrial, ite_eq_left small, boundedPrimeTrial_iff small]
  · simp [acceleratedPrimeTrial, small]

def markedBandPrimesFast (cap edgeLower edgeUpper : ℕ) : List ℕ :=
  let first := max cap edgeLower + 1
  (List.range' first (edgeUpper + 1 - first)).filter acceleratedPrimeTrial

theorem markedBandPrimesFast_eq (cap edgeLower edgeUpper : ℕ) :
    markedBandPrimesFast cap edgeLower edgeUpper = markedBandPrimes cap edgeLower edgeUpper := by
  simp only [markedBandPrimesFast, markedBandPrimes]
  apply List.filter_congr
  intro number rawMember
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro passed
    have prime := (acceleratedPrimeTrial_iff number).mp passed
    have interval := List.mem_range'_1.mp rawMember
    have maximal : max cap edgeLower < number := by omega
    have startWithin : max cap edgeLower + 1 ≤ edgeUpper + 1 := by
      by_contra! outside
      have none := Nat.sub_eq_zero_of_le outside.le
      rw [none] at interval
      omega
    have restored := Nat.sub_add_cancel startWithin
    have member : number ∈ markedBandPrimes cap edgeLower edgeUpper :=
      mem_markedBandPrimes.mpr ⟨(le_max_left _ _).trans_lt maximal,
        (le_max_right _ _).trans_lt maximal, by omega, prime⟩
    exact (List.mem_filter.mp member).2
  · intro passed
    have member : number ∈ markedBandPrimes cap edgeLower edgeUpper :=
      List.mem_filter.mpr ⟨rawMember, passed⟩
    exact (acceleratedPrimeTrial_iff number).mpr (mem_markedBandPrimes.mp member).2.2.2

def markedBandCensusFast (cap edgeLower edgeUpper : ℕ) : ℕ × ℕ :=
  let primes := markedBandPrimesFast cap edgeLower edgeUpper
  (primes.length, (primes.map markedReciprocalTicks).sum)

theorem markedBandCensusFast_eq (cap edgeLower edgeUpper : ℕ) :
    markedBandCensusFast cap edgeLower edgeUpper = markedBandCensus cap edgeLower edgeUpper := by
  simp only [markedBandCensusFast, markedBandCensus, markedBandPrimesFast_eq]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedBandLastFast : markedBandCensusFast 73 192644 209164 = (1343, 668795684550) := by
  decide +kernel

#print axioms markedBandCensusFast_eq
#print axioms pilotMarkedBandLastFast

end UnifiedSievePilot
