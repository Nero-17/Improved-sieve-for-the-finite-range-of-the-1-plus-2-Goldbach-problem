import SwitchedPrincipalShortGate

namespace UnifiedSievePilot

open Finset

/-- The actual short-prime gate equals the old coprimality gate after the
virtually missing part of the principal intersection has been stripped. -/
theorem sprintTailSwitched_shortUnit_eq_old {N radius q : ℕ} (principal : Finset ℕ)
    (shortPrime : q.Prime) (admissible : principal ⊆ switchedEligiblePrimes radius) :
    switchedShortUnitGate N radius q principal =
      if q.Coprime (∏ p ∈ principal \ switchedMissingPrimes N radius, p) then 1 else 0 := by
  let remaining := principal \ switchedMissingPrimes N radius
  have primes : ∀ p ∈ remaining, p.Prime := by
    intro p member
    exact (switchedEligiblePrimes_spec (admissible (mem_sdiff.mp member).1)).2.2
  have productPositive : 0 < ∏ p ∈ remaining, p := prod_pos (fun p member => (primes p member).pos)
  have divides : q ∣ ∏ p ∈ remaining, p ↔ q ∈ remaining := by
    constructor
    · intro factor
      have member := Nat.mem_primeFactors.mpr ⟨shortPrime, factor, productPositive.ne'⟩
      rwa [Nat.primeFactors_prod primes] at member
    · intro member
      rw [← Nat.primeFactors_prod primes] at member
      exact (Nat.mem_primeFactors.mp member).2.1
  have condition : (∀ p ∈ principal, p ∉ switchedMissingPrimes N radius → ¬p ∣ q) ↔
      q.Coprime (∏ p ∈ remaining, p) := by
    rw [shortPrime.coprime_iff_not_dvd, divides]
    constructor
    · intro all included
      exact all q (mem_sdiff.mp included).1 (mem_sdiff.mp included).2 (dvd_refl q)
    · intro outside p member notMissing divisor
      have prime := (switchedEligiblePrimes_spec (admissible member)).2.2
      have equal := (Nat.prime_dvd_prime_iff_eq prime shortPrime).mp divisor
      subst p
      exact outside (mem_sdiff.mpr ⟨member, notMissing⟩)
  unfold switchedShortUnitGate
  by_cases coprime : q.Coprime (∏ p ∈ remaining, p)
  · rw [if_pos (condition.mpr coprime), if_pos coprime]
  · rw [if_neg (fun holds => coprime (condition.mp holds)), if_neg coprime]

#print axioms sprintTailSwitched_shortUnit_eq_old

end UnifiedSievePilot
