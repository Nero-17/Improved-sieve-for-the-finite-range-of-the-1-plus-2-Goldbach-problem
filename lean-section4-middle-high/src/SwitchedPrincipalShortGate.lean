import SwitchedPairPackets

namespace UnifiedSievePilot

open Finset
open scoped Classical

noncomputable section

def switchedShortUnitGate (N radius short : ℕ) (principal : Finset ℕ) : ℝ :=
  if ∀ p ∈ principal, p ∉ switchedMissingPrimes N radius → ¬p ∣ short then 1 else 0

theorem switchedShortUnitGate_bounds (N radius short : ℕ) (principal : Finset ℕ) :
    0 ≤ switchedShortUnitGate N radius short principal ∧
      switchedShortUnitGate N radius short principal ≤ 1 := by
  unfold switchedShortUnitGate
  split <;> norm_num

private theorem switched_divides_triple_iff_short {p radius short r s : ℕ}
    (prime : p.Prime) (within : p ≤ radius) (rPrime : r.Prime) (sPrime : s.Prime)
    (rAbove : radius < r) (sAbove : radius < s) :
    p ∣ short * r * s ↔ p ∣ short := by
  have rUnit : ¬p ∣ r := by
    intro divides
    have equal := (Nat.prime_dvd_prime_iff_eq prime rPrime).mp divides
    omega
  have sUnit : ¬p ∣ s := by
    intro divides
    have equal := (Nat.prime_dvd_prime_iff_eq prime sPrime).mp divides
    omega
  rw [prime.dvd_mul, prime.dvd_mul]
  simp [rUnit, sUnit]

/-- The principal overlap of a Selberg pair affects only the short prime.
The virtual coordinates already supply their exact variance. -/
theorem switchedCommonPrincipal_product_eq_short {N radius short r s : ℕ} (principal : Finset ℕ)
    (eligible : principal ⊆ switchedEligiblePrimes radius)
    (rPrime : r.Prime) (sPrime : s.Prime) (rAbove : radius < r) (sAbove : radius < s) :
    (∏ p ∈ principal, switchedCommonPrincipal N (short * r * s) radius p) =
      switchedShortUnitGate N radius short principal * ∏ p ∈ principal, ((p : ℝ) - 2) := by
  have divides (p : ℕ) (member : p ∈ principal) : p ∣ short * r * s ↔ p ∣ short := by
    obtain ⟨_, within, prime⟩ := switchedEligiblePrimes_spec (eligible member)
    exact switched_divides_triple_iff_short prime within rPrime sPrime rAbove sAbove
  unfold switchedShortUnitGate
  by_cases allUnit : ∀ p ∈ principal, p ∉ switchedMissingPrimes N radius → ¬p ∣ short
  · rw [ite_eq_left allUnit, one_mul]
    apply prod_congr rfl
    intro p member
    unfold switchedCommonPrincipal
    exact ite_eq_right (fun failure => allUnit p member failure.1 ((divides p member).mp failure.2))
  · rw [ite_eq_right allUnit, zero_mul]
    push Not at allUnit
    obtain ⟨p, member, visible, hit⟩ := allUnit
    refine prod_eq_zero (f := fun p => switchedCommonPrincipal N (short * r * s) radius p)
      member ?_
    unfold switchedCommonPrincipal
    exact ite_eq_left ⟨visible, (divides p member).mpr hit⟩

theorem oddSmallHead_unit_triple {p short r s : ℕ}
    (pPrime : p.Prime) (small : p ≤ 7)
    (qPrime : short.Prime) (rPrime : r.Prime) (sPrime : s.Prime)
    (qAbove : 7 < short) (rAbove : 7 < r) (sAbove : 7 < s) :
    ¬p ∣ short * r * s := by
  have reduces := switched_divides_triple_iff_short (short := short) pPrime small rPrime sPrime rAbove sAbove
  intro divides
  have equality := (Nat.prime_dvd_prime_iff_eq pPrime qPrime).mp (reduces.mp divides)
  omega

#print axioms switchedCommonPrincipal_product_eq_short

end

end UnifiedSievePilot
