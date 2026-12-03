import PilotMarkedMassScan

namespace UnifiedSievePilot

def markedReciprocalScale : ℕ := 10 ^ 14

def markedReciprocalTicks (prime : ℕ) : ℕ :=
  (markedReciprocalScale + prime - 2) / (prime - 1)

theorem markedReciprocalTicks_upper {prime : ℕ} (large : 1 < prime) :
    1 / ((prime : ℝ) - 1) ≤ (markedReciprocalTicks prime : ℝ) / markedReciprocalScale := by
  let denominator := prime - 1
  let numerator := markedReciprocalScale + prime - 2
  have denominatorPositive : 0 < denominator := Nat.sub_pos_of_lt large
  have split := Nat.div_add_mod numerator denominator
  rw [Nat.mul_comm denominator] at split
  have remainder := Nat.mod_lt numerator denominatorPositive
  have cross : markedReciprocalScale ≤ (numerator / denominator) * denominator := by
    dsimp [numerator, denominator] at split remainder ⊢
    omega
  have scalePositive : (0 : ℝ) < markedReciprocalScale := by norm_num [markedReciprocalScale]
  have primePositive : 0 < (prime : ℝ) - 1 := by
    have realLarge : (1 : ℝ) < prime := by exact_mod_cast large
    linarith
  apply (div_le_div_iff₀ primePositive scalePositive).mpr
  rw [one_mul]
  have castCross : (markedReciprocalScale : ℝ) ≤ (↑(numerator / denominator) : ℝ) *
      (denominator : ℝ) := by exact_mod_cast cross
  simpa only [markedReciprocalTicks, denominator, numerator, Nat.cast_sub large.le, Nat.cast_one] using castCross

private def markedTrialFactors (prime : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | steps + 1, start =>
    decide (prime % start ≠ 0) && markedTrialFactors prime steps (start + 1)

private theorem markedTrialFactors_iff (prime steps start : ℕ) :
    markedTrialFactors prime steps start = true ↔
      ∀ divisor, start ≤ divisor → divisor < start + steps → ¬ divisor ∣ prime := by
  induction steps generalizing start with
  | zero =>
    simp only [markedTrialFactors, true_iff, Nat.add_zero]
    exact fun _ lower upper => (not_lt_of_ge lower upper).elim
  | succ steps ih =>
    simp only [markedTrialFactors, Bool.and_eq_true, decide_eq_true_eq, ih]
    constructor
    · rintro ⟨head, tail⟩ divisor lower upper
      by_cases first : divisor = start
      · simpa only [first, Nat.dvd_iff_mod_eq_zero] using head
      · exact tail divisor (by omega) (by omega)
    · intro checked
      refine ⟨?_, fun divisor lower upper => checked divisor (by omega) (by omega)⟩
      simpa only [Nat.dvd_iff_mod_eq_zero] using checked start le_rfl (by omega)

private def markedTrialPrime (prime : ℕ) : Bool :=
  decide (2 ≤ prime) && markedTrialFactors prime (prime.sqrt + 1 - 2) 2

private theorem markedTrialPrime_iff (prime : ℕ) : markedTrialPrime prime = true ↔ prime.Prime := by
  rw [Nat.prime_def_le_sqrt]
  simp only [markedTrialPrime, Bool.and_eq_true, decide_eq_true_eq, markedTrialFactors_iff]
  constructor
  · rintro ⟨large, checked⟩
    exact ⟨large, fun divisor low high => checked divisor low (by omega)⟩
  · rintro ⟨large, checked⟩
    exact ⟨large, fun divisor lower upper => checked divisor lower (by omega)⟩

/-- Exhaustive prime count and upward reciprocal ticks on an actual integer
band. The arguments are the floors of the two physical exponential edges. -/
def markedBandPrimes (cap edgeLower edgeUpper : ℕ) : List ℕ :=
  let first := max cap edgeLower + 1
  (List.range' first (edgeUpper + 1 - first)).filter markedTrialPrime

theorem mem_markedBandPrimes {cap edgeLower edgeUpper prime : ℕ} :
    prime ∈ markedBandPrimes cap edgeLower edgeUpper ↔
      cap < prime ∧ edgeLower < prime ∧ prime ≤ edgeUpper ∧ prime.Prime := by
  simp only [markedBandPrimes, List.mem_filter, markedTrialPrime_iff, List.mem_range'_1]
  have interval (first : ℕ) :
      (first ≤ prime ∧ prime < first + (edgeUpper + 1 - first)) ↔
        (first ≤ prime ∧ prime ≤ edgeUpper) := by
    by_cases inside : first ≤ edgeUpper + 1
    · have restored := Nat.sub_add_cancel inside
      omega
    · have empty := Nat.sub_eq_zero_of_le (show edgeUpper + 1 ≤ first by omega)
      omega
  rw [interval]
  simp only [Nat.succ_le_iff, max_lt_iff, and_assoc]

theorem mem_markedBandPrimes_physical {cap edgeLower edgeUpper prime : ℕ}
    {lower upper : ℝ} (lowerNonnegative : 0 ≤ lower) (upperNonnegative : 0 ≤ upper)
    (lowerFloor : ⌊lower⌋₊ = edgeLower) (upperFloor : ⌊upper⌋₊ = edgeUpper) :
    prime ∈ markedBandPrimes cap edgeLower edgeUpper ↔
      cap < prime ∧ lower < (prime : ℝ) ∧ (prime : ℝ) ≤ upper ∧ prime.Prime := by
  rw [mem_markedBandPrimes, ← lowerFloor, ← upperFloor,
    Nat.floor_lt lowerNonnegative, Nat.le_floor_iff upperNonnegative]

def markedBandCensus (cap edgeLower edgeUpper : ℕ) : ℕ × ℕ :=
  let primes := markedBandPrimes cap edgeLower edgeUpper
  (primes.length, (primes.map markedReciprocalTicks).sum)

theorem markedBandCensus_eq_of_caps_le_edge {firstCap secondCap edgeLower : ℕ}
    (edgeUpper : ℕ) (first : firstCap ≤ edgeLower) (second : secondCap ≤ edgeLower) :
    markedBandCensus firstCap edgeLower edgeUpper = markedBandCensus secondCap edgeLower edgeUpper := by
  unfold markedBandCensus markedBandPrimes
  rw [max_eq_right first, max_eq_right second]

theorem markedBandReciprocal_upper (cap edgeLower edgeUpper : ℕ) :
    ((markedBandPrimes cap edgeLower edgeUpper).map (fun prime : ℕ => 1 / ((prime : ℝ) - 1))).sum ≤
      ((markedBandCensus cap edgeLower edgeUpper).2 : ℝ) / markedReciprocalScale := by
  have pointwise (primes : List ℕ) (large : ∀ p ∈ primes, 1 < p) :
      (primes.map (fun prime : ℕ => 1 / ((prime : ℝ) - 1))).sum ≤
      ((primes.map markedReciprocalTicks).sum : ℝ) / markedReciprocalScale := by
    induction primes with
    | nil => simp
    | cons prime remaining ih =>
      simp only [List.map_cons, List.sum_cons, Nat.cast_add, add_div]
      exact add_le_add (markedReciprocalTicks_upper (large prime (by simp)))
        (ih fun p member => large p (List.mem_cons_of_mem _ member))
  apply pointwise
  intro p member
  exact (mem_markedBandPrimes.mp member).2.2.2.one_lt

theorem pilotMarkedBandFirst73 : markedBandCensus 73 77 84 = (2, 2501563477174) := by
  decide +kernel

theorem pilotMarkedBandFirst79 : markedBandCensus 79 77 84 = (1, 1219512195122) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem pilotMarkedBandMiddle : markedBandCensus 73 3712 4031 = (39, 1006131078655) := by
  decide +kernel

#print axioms markedReciprocalTicks_upper
#print axioms mem_markedBandPrimes
#print axioms mem_markedBandPrimes_physical
#print axioms markedBandReciprocal_upper
#print axioms pilotMarkedBandMiddle

end UnifiedSievePilot
