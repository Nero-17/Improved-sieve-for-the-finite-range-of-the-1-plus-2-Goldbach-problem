import SwitchedPilotCompensation
import SwitchedVirtual

namespace UnifiedSievePilot

open Finset
open scoped Classical BigOperators

noncomputable section

def switchedMissingPrimes (N radius : ℕ) : Finset ℕ :=
  (switchedEligiblePrimes radius).filter (· ∣ N)

def switchedVirtualCenteredFactor (N input radius : ℕ) (hits : Finset ℕ) (p : ℕ) : ℝ :=
  if p ∈ switchedMissingPrimes N radius then
    if p ∈ hits then 2 - (p : ℝ) else 1
  else switchedCenteredFactor N input p

def switchedPhysicalSquare (N radius short firstLong secondLong : ℕ) : ℝ :=
  let primes := switchedEligiblePrimes radius
  let missing := (switchedMissingPrimes N radius).toList
  switchedVirtualAverage missing (fun hits =>
    ((∑ factors ∈ switchedDivisorIndices primes radius, switchedDivisorWeight factors *
        ∏ p ∈ factors, switchedVirtualCenteredFactor N (short * firstLong * secondLong) radius hits p) /
      (switchedDivisorMass primes radius -
        switchedDivisorMass primes (radius / short) / ((short : ℝ) - 2))) ^ 2) ∅ /
    switchedVirtualSurvivalProduct missing

/-- The actual variable-radius compensated and virtually normalized square is
a majorant on the prime complements that exceed the Selberg radius. -/
theorem switchedPhysicalSquare_ge_one
    {N radius short firstLong secondLong : ℕ}
    (radiusPositive : 0 < radius)
    (shortPrime : short.Prime) (firstLongPrime : firstLong.Prime)
    (secondLongPrime : secondLong.Prime) (shortLarge : 3 < short)
    (firstAbove : radius < firstLong) (secondAbove : radius < secondLong)
    (complementPrime : (N - short * firstLong * secondLong).Prime)
    (complementAbove : radius < N - short * firstLong * secondLong) :
    1 ≤ switchedPhysicalSquare N radius short firstLong secondLong := by
  unfold switchedPhysicalSquare
  apply switchedVirtualSquare_normalized_ge_one
  · intro p member
    have eligible := (mem_filter.mp (Finset.mem_toList.mp member)).1
    exact (by decide : 2 < 11).trans_le (switchedEligiblePrimes_spec eligible).1
  · apply switchedCompensatedSquare_ge_one _
      (fun p member => (by decide : 2 < 11).trans_le (switchedEligiblePrimes_spec member).1)
      radiusPositive shortLarge
    intro p member
    have ⟨_, bound, prime⟩ := switchedEligiblePrimes_spec member
    by_cases missing : p ∈ switchedMissingPrimes N radius
    · have ne : p ≠ short := by
        intro equal
        subst p
        have dividesN := (mem_filter.mp missing).2
        have dividesProduct : short ∣ short * firstLong * secondLong :=
          dvd_mul_of_dvd_left (dvd_mul_right short firstLong) secondLong
        have divides := Nat.dvd_sub dividesN dividesProduct
        have equality := (Nat.prime_dvd_prime_iff_eq shortPrime complementPrime).mp divides
        omega
      simp [switchedVirtualCenteredFactor, missing, ne]
    · simpa only [switchedVirtualCenteredFactor, if_neg missing] using
        switchedCenteredFactor_at_prime_complement shortPrime firstLongPrime secondLongPrime
          firstAbove secondAbove complementPrime complementAbove prime bound

#print axioms switchedPhysicalSquare_ge_one

end
end UnifiedSievePilot
