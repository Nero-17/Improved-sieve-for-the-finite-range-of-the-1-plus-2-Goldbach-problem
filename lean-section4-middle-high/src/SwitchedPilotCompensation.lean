import SwitchedGeometry
import SwitchedMajorant

namespace UnifiedSievePilot

open Finset Real
open scoped Classical BigOperators

noncomputable section

def switchedEligiblePrimes (radius : ℕ) : Finset ℕ :=
  (Finset.Icc 11 radius).filter Nat.Prime

theorem switchedEligiblePrimes_spec {p radius : ℕ}
    (member : p ∈ switchedEligiblePrimes radius) : 11 ≤ p ∧ p ≤ radius ∧ p.Prime := by
  obtain ⟨rangeMember, prime⟩ := mem_filter.mp member
  obtain ⟨lower, upper⟩ := mem_Icc.mp rangeMember
  exact ⟨lower, upper, prime⟩

/-- If the restricted radius is below every eligible prime, only the
empty squarefree index can enter the Selberg divisor mass. -/
theorem switchedDivisorMass_eq_one_of_small {primes : Finset ℕ} {radius : ℕ}
    (radiusPositive : 0 < radius) (small : ∀ p ∈ primes, radius < p) :
    switchedDivisorMass primes radius = 1 := by
  have indices : switchedDivisorIndices primes radius = {∅} := by
    ext factors
    simp only [mem_singleton, switchedDivisorIndices, mem_filter, mem_powerset]
    constructor
    · rintro ⟨subset, bound⟩
      by_contra nonempty
      obtain ⟨p, member⟩ := Finset.nonempty_iff_ne_empty.mpr nonempty
      have remainingPositive : 1 ≤ ∏ q ∈ factors.erase p, q := by
        apply Finset.one_le_prod
        intro q inErase
        have larger := small q (subset (mem_erase.mp inErase).2)
        omega
      have pLe : p ≤ ∏ q ∈ factors, q := by
        have eraseProduct : p * (∏ q ∈ factors.erase p, q) = ∏ q ∈ factors, q := by
          first
          | exact Finset.mul_prod_erase (fun q : ℕ => q) factors member
          | exact Finset.mul_prod_erase factors (fun q : ℕ => q) member
        rw [← eraseProduct]
        simpa using Nat.mul_le_mul_left p remainingPositive
      exact (small p (subset member)).not_ge (pLe.trans bound)
    · rintro rfl
      simp [show 1 ≤ radius from radiusPositive]
  simp [switchedDivisorMass, indices, switchedDivisorWeight]

theorem switchedDivisorMass_zero (primes : Finset ℕ)
    (large : ∀ p ∈ primes, 0 < p) : switchedDivisorMass primes 0 = 0 := by
  have noIndices : switchedDivisorIndices primes 0 = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro factors member
    obtain ⟨inUniverse, productBound⟩ := mem_filter.mp member
    have positive : 0 < ∏ p ∈ factors, p :=
      Finset.prod_pos fun p member => large p ((mem_powerset.mp inUniverse) member)
    exact positive.not_ge productBound
  simp [switchedDivisorMass, noIndices]

/-- The pilot short prime can collide only with its singleton divisor.
Consequently the correction uses exactly one unit of restricted divisor mass
when the short prime is within the Selberg radius. -/
theorem switchedPilot_restrictedMass {length : ℝ} {short : ℕ}
    (lower : 46.43 ≤ length) (upper : length ≤ 46.67)
    (shortAbove : exp (3 * length / 32) < (short : ℝ)) :
    let radius := ⌊switchedRadius length⌋₊
    switchedDivisorMass (switchedEligiblePrimes radius) (radius / short) =
      if short ≤ radius then 1 else 0 := by
  intro radius
  have geometry := switched_pilot_geometry lower upper
  have radiusUpper : radius < 731 :=
    (Nat.floor_lt (switchedRadius_pos length).le).mpr (by exact geometry.2.1)
  have shortLower : 77 < short := by exact_mod_cast geometry.2.2.1.trans shortAbove
  have shortPositive : 0 < short := by omega
  have quotientUpper : radius / short < 11 := by
    apply (Nat.div_lt_iff_lt_mul shortPositive).mpr
    omega
  by_cases occurs : short ≤ radius
  · rw [if_pos occurs]
    apply switchedDivisorMass_eq_one_of_small
    · exact (Nat.le_div_iff_mul_le shortPositive).mpr (by simpa using occurs)
    · intro p member
      exact quotientUpper.trans_le (switchedEligiblePrimes_spec member).1
  · rw [if_neg occurs, Nat.div_eq_of_lt (lt_of_not_ge occurs)]
    exact switchedDivisorMass_zero _ fun p member => by
      have := (switchedEligiblePrimes_spec member).1
      omega

#print axioms switchedPilot_restrictedMass

end
end UnifiedSievePilot
