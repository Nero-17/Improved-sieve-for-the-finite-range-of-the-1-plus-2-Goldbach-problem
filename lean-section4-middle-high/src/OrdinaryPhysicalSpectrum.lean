import OrdinaryRootTransport
import OrdinaryAcceptedFamily

namespace UnifiedSievePilot

private theorem ordinaryRootCorner_exists (primes : List ℕ) (before : ℕ) {p : ℕ}
    (member : p ∈ primes) : ∃ item ∈ rootCorners primes before, item.prime = p := by
  induction primes generalizing before with
  | nil => simp at member
  | cons q tail ih =>
    rcases List.mem_cons.mp member with rfl | rest
    · exact ⟨_, List.mem_cons_self, rfl⟩
    · obtain ⟨item, contained, equality⟩ := ih _ rest
      exact ⟨item, List.mem_cons_of_mem _ contained, equality⟩

private def ordinaryCornersOrdered (cap : ℕ) : Bool :=
  let corners := rootCorners (rootPrimes cap) 1
  corners.all fun q => corners.all fun p => decide (q.prime < p.prime → q.upper ≤ p.lower)

private def ordinaryCornersLarge (cap : ℕ) : Bool :=
  (rootCorners (rootPrimes cap) 1).all fun p =>
    decide ((49 : ℕ) * (32 * rootPrimeProduct (rootPrimes cap)) ≤ 1000 * p.lower)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem ordinaryCornersOrdered_pilot : ordinaryCornersOrdered 73 = true ∧
    ordinaryCornersOrdered 79 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem ordinaryCornersLarge_pilot : ordinaryCornersLarge 73 = true ∧
    ordinaryCornersLarge 79 = true := by decide +kernel

theorem ordinaryPilot_actualLabelLaws {length : ℝ}
    (left : (4643 / 100 : ℝ) ≤ length) (right : length ≤ (4667 / 100 : ℝ))
    (sample : ℕ → ℝ) (sampleUnit : ∀ p, 0 ≤ sample p ∧ sample p ≤ 1) :
    let cap := ordinaryPilotRootCap (Real.exp ((3 / 32 : ℝ) * length))
    let primes := (rootPrimes cap).toFinset
    let label := fun p => ordinaryPhysicalLabel length sample p / length
    (∀ p ∈ primes, (49 / 1000 : ℝ) ≤ label p) ∧
      (∀ p ∈ primes, ∀ q ∈ primes, q ≤ p → label q ≤ label p) := by
  dsimp only
  let cutoff := Real.exp ((3 / 32 : ℝ) * length)
  let cap := ordinaryPilotRootCap cutoff
  let denominator : ℝ := (32 * rootPrimeProduct (rootPrimes cap) : ℕ)
  have capCases : cap = 73 ∨ cap = 79 := by
    unfold cap ordinaryPilotRootCap
    split <;> simp
  have denominatorPositive : 0 < denominator := by
    have integerPositive : 0 < 32 * rootPrimeProduct (rootPrimes cap) := by
      rcases capCases with small | large
      · rw [small, pilotRootPrimes73]
        decide +kernel
      · rw [large, pilotRootPrimes79]
        decide +kernel
    exact Nat.cast_pos.mpr integerPositive
  have largeCorners : ordinaryCornersLarge cap = true := by
    rcases capCases with small | large
    · simpa only [small] using ordinaryCornersLarge_pilot.1
    · simpa only [large] using ordinaryCornersLarge_pilot.2
  have orderedCorners : ordinaryCornersOrdered cap = true := by
    rcases capCases with small | large
    · simpa only [small] using ordinaryCornersOrdered_pilot.1
    · simpa only [large] using ordinaryCornersOrdered_pilot.2
  constructor
  · intro p member
    obtain ⟨item, inside, rfl⟩ := ordinaryRootCorner_exists (rootPrimes cap) 1
      (List.mem_toFinset.mp member)
    have check := List.all_eq_true.mp largeCorners item inside
    have integer : (49 : ℕ) * (32 * rootPrimeProduct (rootPrimes cap)) ≤ 1000 * item.lower :=
      of_decide_eq_true check
    have asReal : (49 : ℝ) * denominator ≤ 1000 * (item.lower : ℝ) := by
      dsimp only [denominator]
      exact_mod_cast integer
    have ratio : (49 / 1000 : ℝ) ≤ (item.lower : ℝ) / denominator := by
      apply (le_div_iff₀ denominatorPositive).2
      linarith only [asReal]
    exact ratio.trans (ordinaryPilotRootCorner_bounds left right sample item inside
      (sampleUnit _).1 (sampleUnit _).2).1
  · intro p pMember q qMember order
    rcases order.eq_or_lt with rfl | strict
    · exact le_rfl
    obtain ⟨high, highInside, rfl⟩ := ordinaryRootCorner_exists (rootPrimes cap) 1
      (List.mem_toFinset.mp pMember)
    obtain ⟨low, lowInside, rfl⟩ := ordinaryRootCorner_exists (rootPrimes cap) 1
      (List.mem_toFinset.mp qMember)
    have check := List.all_eq_true.mp (List.all_eq_true.mp orderedCorners low lowInside) high highInside
    have integer : low.upper ≤ high.lower := of_decide_eq_true check strict
    exact (ordinaryPilotRootCorner_bounds left right sample low lowInside (sampleUnit _).1 (sampleUnit _).2).2.trans
      ((div_le_div_of_nonneg_right (by exact_mod_cast integer : (low.upper : ℝ) ≤ high.lower)
        denominatorPositive.le).trans
        (ordinaryPilotRootCorner_bounds left right sample high highInside (sampleUnit _).1 (sampleUnit _).2).1)

theorem ordinaryPilot_actualConductorMoments {number : ℕ} (numberPositive : 0 < number)
    (left : (4643 / 100 : ℝ) ≤ Real.log (number : ℝ))
    (right : Real.log (number : ℝ) ≤ (4667 / 100 : ℝ))
    (sample : ℕ → ℝ) (sampleUnit : ∀ p, 0 ≤ sample p ∧ sample p ≤ 1)
    (parity : OrdinaryParity) {level : ℝ} (levelBound : level ≤ 19 / 40) :
    let length := Real.log (number : ℝ)
    let primes := (rootPrimes (ordinaryPilotRootCap (Real.exp ((3 / 32 : ℝ) * length)))).toFinset
    let family := ordinaryAcceptedFamily primes parity (fun p => ordinaryPhysicalLabel length sample p / length) level
    (∑ conductor ∈ primes.powerset, |ordinaryConductorPolynomial family conductor ordinaryPrimeDensity 1| *
        ∏ p ∈ conductor, (1 - ordinaryPrimeDensity p)) =
      (∑ divisor ∈ family, ∏ p ∈ divisor, (1 - 2 * ordinaryPrimeDensity p)) ∧
    (∑ conductor ∈ primes.powerset, |ordinaryConductorPolynomial family conductor ordinaryPrimeDensity 1| *
        ((∏ p ∈ conductor, (1 - ordinaryPrimeDensity p)) *
          ∑ p ∈ conductor, Real.log (p : ℝ))) =
      (∑ divisor ∈ family, ∑ p ∈ divisor,
        ((1 - ordinaryPrimeDensity p) * Real.log (p : ℝ)) *
          ∏ q ∈ divisor.erase p, (1 - 2 * ordinaryPrimeDensity q)) := by
  dsimp only
  let length := Real.log (number : ℝ)
  let cutoff := Real.exp ((3 / 32 : ℝ) * length)
  let cap := ordinaryPilotRootCap cutoff
  let primes := (rootPrimes cap).toFinset
  let label := fun p => ordinaryPhysicalLabel length sample p / length
  have uniform := ordinaryPilot_actualLabelLaws left right sample sampleUnit
  have bound := ordinaryPilot_primeCutoff left right
  have notPrime : cutoff ≠ 79 := ordinaryPrimeCutoff_ne_prime numberPositive (by decide : Nat.Prime 79)
  have physicalPrimes : primes = ordinaryPrimePrefix ⌊cutoff⌋₊ := by
    unfold primes
    rw [rootPrimes_toFinset_eq_ordinaryPrimePrefix, ordinaryPilot_realPrefix bound.1 bound.2]
    unfold cap ordinaryPilotRootCap
    by_cases below : cutoff < 79
    · rw [if_pos below, if_pos below.le]
    · rw [if_neg below, if_neg (fun atMost => notPrime (le_antisymm atMost (le_of_not_gt below)))]
  apply ordinaryActualConductorMoments primes (ordinaryAcceptedFamily primes parity label level)
    (ordinaryAcceptedFamily_supported primes parity label level)
    (ordinaryAcceptedFamily_pilotDegree primes parity label level levelBound uniform.1)
    (ordinaryAcceptedFamily_downward primes parity label level uniform.2)
  · intro p member
    rw [physicalPrimes] at member
    exact (by decide : 2 < 7).trans (Finset.mem_filter.mp member).2.1
  · rw [physicalPrimes]
    exact (ordinaryPilot_realPrefix_primeDensity bound.1 bound.2).le

#print axioms ordinaryPilot_actualLabelLaws
#print axioms ordinaryPilot_actualConductorMoments

end UnifiedSievePilot
