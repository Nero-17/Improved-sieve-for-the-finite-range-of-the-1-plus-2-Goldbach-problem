import RowAssembly
import PilotOrdinaryDensity

namespace UnifiedSievePilot

open Finset Real

noncomputable section

def ordinaryHeadPrimes : Finset ℕ := {3, 5, 7}

def ordinaryHeadVolume (N : ℕ) : ℝ :=
  ∏ p ∈ ordinaryHeadPrimes, (1 - ordinaryLocalDensity N p)

theorem mem_ordinaryHeadPrimes_iff (p : ℕ) :
    p ∈ ordinaryHeadPrimes ↔ 2 < p ∧ p ≤ 7 ∧ p.Prime := by
  by_cases upper : p ≤ 7
  · interval_cases p <;> norm_num [ordinaryHeadPrimes, Nat.prime_def_lt]
  · have outside : ¬ (p = 3 ∨ p = 5 ∨ p = 7) := by omega
    simp [ordinaryHeadPrimes, outside, upper]

theorem density_product_eq_filter (N : ℕ) (primes : Finset ℕ)
    (oddPrimes : ∀ p ∈ primes, 2 < p) :
    (∏ p ∈ primes, (1 - ordinaryLocalDensity N p)) =
      ∏ p ∈ primes.filter (fun p => ¬p ∣ N), (1 - rootPrimeDensity p) := by
  classical
  rw [Finset.prod_filter]
  apply prod_congr rfl
  intro p member
  by_cases divisor : p ∣ N <;> simp [ordinaryLocalDensity, oddPrimes p member, divisor]

theorem ordinaryScale_head_mul_tail {N : ℕ}
    (cutoffHead : 7 ≤ exp ((3 / 32) * log (N : ℝ))) :
    let tail := ordinaryPrimePrefix ⌊exp ((3 / 32) * log (N : ℝ))⌋₊
    sieveScale N = ((N : ℝ) / 6) * ordinaryHeadVolume N *
      ∏ p ∈ tail, (1 - ordinaryLocalDensity N p) := by
  classical
  intro tail
  let cutoff := exp ((3 / 32) * log (N : ℝ))
  have headBelow : 7 ≤ ⌊cutoff⌋₊ := (Nat.le_floor_iff (exp_pos _).le).mpr cutoffHead
  have headOdd : ∀ p ∈ ordinaryHeadPrimes, 2 < p :=
    fun p member => ((mem_ordinaryHeadPrimes_iff p).mp member).1
  have tailOdd : ∀ p ∈ tail, 2 < p := by
    intro p member
    have above : 7 < p := (mem_filter.mp member).2.1
    omega
  have disjoint : Disjoint ordinaryHeadPrimes tail := by
    rw [Finset.disjoint_left]
    intro p head tailMember
    have small := ((mem_ordinaryHeadPrimes_iff p).mp head).2.1
    have large : 7 < p := (mem_filter.mp tailMember).2.1
    omega
  have support : sievePrimes N = (ordinaryHeadPrimes ∪ tail).filter (fun p => ¬p ∣ N) := by
    ext p
    simp only [sievePrimes, mem_filter, mem_range, mem_union, mem_ordinaryHeadPrimes_iff]
    constructor
    · rintro ⟨below, prime, above, deleted⟩
      refine ⟨?_, deleted⟩
      by_cases atHead : p ≤ 7
      · exact Or.inl ⟨above, atHead, prime⟩
      · exact Or.inr (mem_filter.mpr ⟨mem_range.mpr below, Nat.lt_of_not_ge atHead, prime⟩)
    · rintro ⟨atHead | atTail, deleted⟩
      · exact ⟨Nat.lt_succ_of_le (atHead.2.1.trans headBelow), atHead.2.2, atHead.1, deleted⟩
      · obtain ⟨below, above, prime⟩ := mem_filter.mp atTail
        exact ⟨mem_range.mp below, prime, by omega, deleted⟩
  unfold sieveScale ordinaryHeadVolume
  rw [support]
  change ((N : ℝ) / 6) * (∏ p ∈ (ordinaryHeadPrimes ∪ tail).filter (fun p => ¬p ∣ N),
    (1 - rootPrimeDensity p)) = _
  rw [← density_product_eq_filter N (ordinaryHeadPrimes ∪ tail) (fun p member =>
    (mem_union.mp member).elim (headOdd p) (tailOdd p)), Finset.prod_union disjoint]
  ring

#print axioms ordinaryScale_head_mul_tail

end

end UnifiedSievePilot
