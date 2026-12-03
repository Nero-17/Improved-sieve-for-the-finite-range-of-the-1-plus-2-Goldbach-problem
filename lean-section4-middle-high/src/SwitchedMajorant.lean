import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-! The squarefree Selberg divisor mass and short-prime compensation. -/
namespace UnifiedSievePilot

open Finset
open scoped Classical BigOperators

noncomputable section

def switchedDivisorIndices (primes : Finset ℕ) (radius : ℕ) : Finset (Finset ℕ) :=
  primes.powerset.filter (fun factors => (∏ p ∈ factors, p) ≤ radius)

def switchedDivisorWeight (factors : Finset ℕ) : ℝ :=
  ∏ p ∈ factors, 1 / ((p : ℝ) - 2)

def switchedDivisorMass (primes : Finset ℕ) (radius : ℕ) : ℝ :=
  ∑ factors ∈ switchedDivisorIndices primes radius, switchedDivisorWeight factors

private theorem switchedDivisorWeight_nonneg {primes factors : Finset ℕ}
    (large : ∀ p ∈ primes, 2 < p) (subset : factors ⊆ primes) :
    0 ≤ switchedDivisorWeight factors := by
  unfold switchedDivisorWeight
  apply prod_nonneg
  intro p member
  have hp : (2 : ℝ) < p := by exact_mod_cast large p (subset member)
  exact div_nonneg zero_le_one (sub_nonneg.mpr hp.le)

theorem switchedDivisorMass_pos {primes : Finset ℕ} {radius : ℕ}
    (large : ∀ p ∈ primes, 2 < p) (radiusPositive : 0 < radius) :
    0 < switchedDivisorMass primes radius := by
  unfold switchedDivisorMass
  have empty : ∅ ∈ switchedDivisorIndices primes radius := by
    simp [switchedDivisorIndices, show 1 ≤ radius from radiusPositive]
  have bound := single_le_sum (s := switchedDivisorIndices primes radius)
    (f := switchedDivisorWeight)
    (fun factors member => switchedDivisorWeight_nonneg large
      (mem_powerset.mp (mem_filter.mp member).1)) empty
  have weightEmpty : switchedDivisorWeight ∅ = 1 := by simp [switchedDivisorWeight]
  rw [weightEmpty] at bound
  exact zero_lt_one.trans_le bound

/-- The mass deleted by a short-prime collision is at most
`G(radius / short) / (short - 2)`. The residual index bound is integral. -/
theorem switchedDivisorMass_collision_le {primes : Finset ℕ} {radius short : ℕ}
    (large : ∀ p ∈ primes, 2 < p) (shortLarge : 2 < short) :
    (∑ factors ∈ (switchedDivisorIndices primes radius).filter (short ∈ ·),
      switchedDivisorWeight factors) ≤
      switchedDivisorMass primes (radius / short) / ((short : ℝ) - 2) := by
  classical
  let indices := (switchedDivisorIndices primes radius).filter (short ∈ ·)
  let smaller := switchedDivisorIndices primes (radius / short)
  let eraseShort (factors : Finset ℕ) := factors.erase short
  have shortPositive : 0 < short := by omega
  have denominatorNonnegative : (0 : ℝ) ≤ (short : ℝ) - 2 := by
    exact sub_nonneg.mpr (by exact_mod_cast shortLarge.le)
  have mapsTo (factors : Finset ℕ) (member : factors ∈ indices) :
      eraseShort factors ∈ smaller := by
    obtain ⟨admissible, occurs⟩ := mem_filter.mp member
    obtain ⟨inUniverse, productBound⟩ := mem_filter.mp admissible
    have erasedSubset : eraseShort factors ⊆ primes :=
      (erase_subset _ _).trans (mem_powerset.mp inUniverse)
    have erasedBound : (∏ p ∈ eraseShort factors, p) ≤ radius / short := by
      apply (Nat.le_div_iff_mul_le shortPositive).2
      change (∏ p ∈ factors.erase short, p) * short ≤ radius
      rw [mul_comm]
      have eraseProduct : short * (∏ p ∈ factors.erase short, p) = ∏ p ∈ factors, p := by
        first
        | exact Finset.mul_prod_erase (fun p : ℕ => p) factors occurs
        | exact Finset.mul_prod_erase factors (fun p : ℕ => p) occurs
      exact eraseProduct.trans_le productBound
    exact mem_filter.mpr ⟨mem_powerset.mpr erasedSubset, erasedBound⟩
  have inj : Set.InjOn eraseShort ↑indices := by
    intro first firstMember second secondMember equal
    have firstOccurs := (mem_filter.mp (show first ∈ indices from firstMember)).2
    have secondOccurs := (mem_filter.mp (show second ∈ indices from secondMember)).2
    have ident := congrArg (insert short) equal
    simpa only [eraseShort, insert_erase firstOccurs, insert_erase secondOccurs] using ident
  change (∑ factors ∈ indices, switchedDivisorWeight factors) ≤
    (∑ factors ∈ smaller, switchedDivisorWeight factors) / ((short : ℝ) - 2)
  simp only [div_eq_mul_inv, Finset.sum_mul]
  apply sum_le_sum_of_injOn eraseShort inj
  · intro factors member
    obtain ⟨original, originalMember, equal⟩ := mem_image.mp member
    exact equal ▸ mapsTo original originalMember
  · intro factors member
    have occurs := (mem_filter.mp (show factors ∈ indices from member)).2
    have eraseProduct : (1 / ((short : ℝ) - 2)) *
        (∏ p ∈ factors.erase short, 1 / ((p : ℝ) - 2)) =
        ∏ p ∈ factors, 1 / ((p : ℝ) - 2) := by
      first
      | exact Finset.mul_prod_erase (fun p : ℕ => 1 / ((p : ℝ) - 2)) factors occurs
      | exact Finset.mul_prod_erase factors (fun p : ℕ => 1 / ((p : ℝ) - 2)) occurs
    simpa only [switchedDivisorWeight, eraseShort, one_div, mul_comm] using eraseProduct.symm.le
  · intro factors member _
    exact mul_nonneg (switchedDivisorWeight_nonneg large
      (mem_powerset.mp (mem_filter.mp member).1)) (inv_nonneg.mpr denominatorNonnegative)

/-- The actual centered polynomial at prime inputs, after deleting the only
possible nonunit collision. Here `coordinates p` are the centered local factors. -/
theorem switchedCenteredPolynomial_collision_eq
    (primes : Finset ℕ) (radius short : ℕ) (coordinates : ℕ → ℝ)
    (collision : ∀ p ∈ primes, coordinates p = if p = short then 0 else 1) :
    (∑ factors ∈ switchedDivisorIndices primes radius,
      switchedDivisorWeight factors * ∏ p ∈ factors, coordinates p) =
    switchedDivisorMass primes radius -
      ∑ factors ∈ (switchedDivisorIndices primes radius).filter (short ∈ ·),
        switchedDivisorWeight factors := by
  classical
  unfold switchedDivisorMass
  rw [sum_filter, ← sum_sub_distrib]
  apply sum_congr rfl
  intro factors member
  have subset := mem_powerset.mp (mem_filter.mp member).1
  by_cases occurs : short ∈ factors
  · have zero : coordinates short = 0 := by simp [collision short (subset occurs)]
    rw [← Finset.mul_prod_erase _ _ occurs, zero, zero_mul, mul_zero, if_pos occurs, sub_self]
  · have productOne : (∏ p ∈ factors, coordinates p) = 1 := by
      apply Finset.prod_eq_one
      intro p inFactors
      have ne : p ≠ short := by rintro rfl; exact occurs inFactors
      simp [collision p (subset inFactors), ne]
    rw [productOne, mul_one, if_neg occurs, sub_zero]

theorem switchedDivisorMass_mono {primes : Finset ℕ} (large : ∀ p ∈ primes, 2 < p) :
    Monotone (switchedDivisorMass primes) := by
  intro lower upper ordered
  unfold switchedDivisorMass
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro factors member
    obtain ⟨eligible, bound⟩ := mem_filter.mp member
    exact mem_filter.mpr ⟨eligible, bound.trans ordered⟩
  · intro factors member _
    exact switchedDivisorWeight_nonneg large (mem_powerset.mp (mem_filter.mp member).1)

theorem switchedCompensator_denominator_pos
    {primes : Finset ℕ} {radius short : ℕ}
    (large : ∀ p ∈ primes, 2 < p) (radiusPositive : 0 < radius) (shortLarge : 3 < short) :
    0 < switchedDivisorMass primes radius -
      switchedDivisorMass primes (radius / short) / ((short : ℝ) - 2) := by
  have positive := switchedDivisorMass_pos large radiusPositive
  have smaller := switchedDivisorMass_mono large (Nat.div_le_self radius short)
  have castShort : (3 : ℝ) < short := by exact_mod_cast shortLarge
  have key : switchedDivisorMass primes (radius / short) <
      switchedDivisorMass primes radius * ((short : ℝ) - 2) :=
    smaller.trans_lt (lt_mul_of_one_lt_right positive (by linarith))
  exact sub_pos.mpr ((div_lt_iff₀ (by linarith : 0 < (short : ℝ) - 2)).mpr key)

/-- Selberg's compensation at a prime input for the finite, variable-radius
square in the manuscript, expressed as a finite polynomial. -/
theorem switchedCompensatedSquare_ge_one
    {primes : Finset ℕ} {radius short : ℕ} (coordinates : ℕ → ℝ)
    (large : ∀ p ∈ primes, 2 < p) (radiusPositive : 0 < radius) (shortLarge : 3 < short)
    (collision : ∀ p ∈ primes, coordinates p = if p = short then 0 else 1) :
    1 ≤
      ((∑ factors ∈ switchedDivisorIndices primes radius,
        switchedDivisorWeight factors * ∏ p ∈ factors, coordinates p) /
        (switchedDivisorMass primes radius -
          switchedDivisorMass primes (radius / short) / ((short : ℝ) - 2))) ^ 2 := by
  have available := switchedCompensator_denominator_pos large radiusPositive shortLarge
  have bound := switchedDivisorMass_collision_le large (by omega : 2 < short) (radius := radius)
  have ratio : 1 ≤ (∑ factors ∈ switchedDivisorIndices primes radius,
        switchedDivisorWeight factors * ∏ p ∈ factors, coordinates p) /
        (switchedDivisorMass primes radius -
          switchedDivisorMass primes (radius / short) / ((short : ℝ) - 2)) := by
    apply (one_le_div available).mpr
    rw [switchedCenteredPolynomial_collision_eq primes radius short coordinates collision]
    linarith only [bound]
  nlinarith [sq_nonneg ((∑ factors ∈ switchedDivisorIndices primes radius,
        switchedDivisorWeight factors * ∏ p ∈ factors, coordinates p) /
        (switchedDivisorMass primes radius -
          switchedDivisorMass primes (radius / short) / ((short : ℝ) - 2)) - 1)]

/-- The centered local factor, zero at a nonunit of the small-prime modulus.
For an input below N the tested residue is equivalently divisibility of N minus
that input. -/
def switchedCenteredFactor (N input p : ℕ) : ℝ :=
  if p ∣ input then 0 else 1 - ((p : ℝ) - 1) * (if p ∣ N - input then 1 else 0)

theorem switchedCenteredFactor_at_prime_complement
    {N short firstLong secondLong radius p : ℕ}
    (shortPrime : short.Prime) (firstLongPrime : firstLong.Prime)
    (secondLongPrime : secondLong.Prime)
    (firstAbove : radius < firstLong) (secondAbove : radius < secondLong)
    (complementPrime : (N - short * firstLong * secondLong).Prime)
    (complementAbove : radius < N - short * firstLong * secondLong)
    (pPrime : p.Prime) (pBound : p ≤ radius) :
    switchedCenteredFactor N (short * firstLong * secondLong) p =
      if p = short then 0 else 1 := by
  have notDivides {k : ℕ} (prime : k.Prime) (above : radius < k) : ¬ p ∣ k := by
    intro divides
    have eq := (Nat.prime_dvd_prime_iff_eq pPrime prime).mp divides
    omega
  have compNot := notDivides complementPrime complementAbove
  have firstNot := notDivides firstLongPrime firstAbove
  have secondNot := notDivides secondLongPrime secondAbove
  have productCondition : p ∣ short * firstLong * secondLong ↔ p = short := by
    simp only [pPrime.dvd_mul, Nat.prime_dvd_prime_iff_eq pPrime shortPrime, firstNot, secondNot,
      or_false]
  simp [switchedCenteredFactor, productCondition, compNot]

/-- The manuscript's compensated Selberg square is genuinely at least one on
the prime complements that exceed its own radius. -/
theorem switchedActualCompensatedSquare_ge_one
    {N short firstLong secondLong radius : ℕ} {primes : Finset ℕ}
    (radiusPositive : 0 < radius)
    (primeSupport : ∀ p ∈ primes, p.Prime ∧ 2 < p ∧ p ≤ radius)
    (shortPrime : short.Prime) (firstLongPrime : firstLong.Prime)
    (secondLongPrime : secondLong.Prime) (shortLarge : 3 < short)
    (firstAbove : radius < firstLong) (secondAbove : radius < secondLong)
    (complementPrime : (N - short * firstLong * secondLong).Prime)
    (complementAbove : radius < N - short * firstLong * secondLong) :
    1 ≤
      ((∑ factors ∈ switchedDivisorIndices primes radius, switchedDivisorWeight factors *
        ∏ p ∈ factors, switchedCenteredFactor N (short * firstLong * secondLong) p) /
        (switchedDivisorMass primes radius -
          switchedDivisorMass primes (radius / short) / ((short : ℝ) - 2))) ^ 2 := by
  apply switchedCompensatedSquare_ge_one _ (fun p member => (primeSupport p member).2.1)
    radiusPositive shortLarge
  intro p member
  exact switchedCenteredFactor_at_prime_complement shortPrime firstLongPrime secondLongPrime
    firstAbove secondAbove complementPrime complementAbove (primeSupport p member).1 (primeSupport p member).2.2

#print axioms switchedDivisorMass_collision_le
#print axioms switchedCenteredPolynomial_collision_eq
#print axioms switchedCompensatedSquare_ge_one
#print axioms switchedActualCompensatedSquare_ge_one

end
end UnifiedSievePilot
