import PilotPoissonSpectralIntegral
import SwitchedPacketMass
import SwitchedPacketCoordinates

namespace UnifiedSievePilot

open Finset ChenSections.PrimitiveCharacters
open scoped Classical BigOperators

noncomputable section

private theorem headedProduct_totient (primes : Finset ℕ) (prime : ∀ p ∈ primes, p.Prime) :
    (((∏ p ∈ primes, p : ℕ).totient : ℕ) : ℝ) = ∏ p ∈ primes, ((p : ℝ) - 1) := by
  induction primes using Finset.induction_on with
  | empty => simp
  | @insert p rest outside previous =>
    have head := prime p (mem_insert_self _ _)
    have tail (q : ℕ) (member : q ∈ rest) := prime q (mem_insert_of_mem member)
    have coprime : p.Coprime (∏ q ∈ rest, q) :=
      Nat.coprime_prod_right_iff.mpr fun q member =>
        (Nat.coprime_primes head (tail q member)).mpr (fun equality => outside (equality ▸ member))
    rw [prod_insert outside, Nat.totient_mul coprime, Nat.totient_prime head, Nat.cast_mul,
      Nat.cast_sub head.one_le, Nat.cast_one, prod_insert outside, previous tail]

theorem switchedPrimitiveProduct_card (primes : Finset ℕ) (prime : ∀ p ∈ primes, p.Prime) :
    ((primitiveFamily (∏ p ∈ primes, p)).card : ℝ) =
      ∏ p ∈ primes, ((p : ℝ) - 2) := by
  let modulus := ∏ p ∈ primes, p
  have positive : 0 < modulus := prod_pos fun p member => (prime p member).pos
  have totientPositive : 0 < ((modulus.totient : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.totient_pos.mpr positive)
  have count := pilotPoissonPrimitiveFamilyDensity
    (ChenSections.SharedWindows.squarefree_prime_product primes prime)
  change ((primitiveFamily modulus).card : ℝ) / (modulus.totient : ℝ) =
    ChenSections.SharedWindows.density modulus at count
  have complete := (div_eq_iff totientPositive.ne').mp count
  have support : modulus.primeFactors = primes := Nat.primeFactors_prod prime
  rw [complete, ChenSections.SharedWindows.density, support, headedProduct_totient primes prime,
    ← Finset.prod_mul_distrib]
  apply prod_congr rfl
  intro p member
  have realAbove : (1 : ℝ) < p := by exact_mod_cast (prime p member).one_lt
  exact div_mul_cancel₀ _ (sub_ne_zero.mpr realAbove.ne')

/-- The normalized primitive count pays for the active-head coefficients as
well as the exclusive tail coordinates. This is the exact unspaced mass
assigned to an individual physical packet before dyadic grouping. -/
theorem switchedHeadedPacket_mass_eq {N radius : ℕ}
    {first second selected head : Finset ℕ}
    (eligible : first ∪ second ⊆ switchedEligiblePrimes radius)
    (selectedCommon : selected ⊆ first ∩ second) (headSubset : head ⊆ switchedActiveHead N) :
    let principal := (first ∩ second) \ selected
    let tail := selected ∪ ((first \ second) ∪ (second \ first))
    let active := head ∪ tail
    switchedDivisorWeight first * switchedDivisorWeight second * switchedDivisorWeight head *
      (∏ p ∈ principal, ((p : ℝ) - 2)) * (∏ p ∈ selected, ((p : ℝ) - 3)) *
      ((primitiveFamily (∏ p ∈ active, p)).card : ℝ) =
      switchedDivisorWeight principal * ∏ p ∈ selected, (((p : ℝ) - 3) / ((p : ℝ) - 2)) := by
  intro principal tail active
  have inTail (p : ℕ) (member : p ∈ tail) : p ∈ first ∪ second := by
    rcases mem_union.mp member with chosen | exclusive
    · exact mem_union_left _ (mem_inter.mp (selectedCommon chosen)).1
    · rcases mem_union.mp exclusive with onFirst | onSecond
      · exact mem_union_left _ (mem_sdiff.mp onFirst).1
      · exact mem_union_right _ (mem_sdiff.mp onSecond).1
  have headDisjoint : Disjoint head tail :=
    switchedHead_tail_disjoint.mono headSubset (fun p member => eligible (inTail p member))
  have headPrime (p : ℕ) (member : p ∈ head) : 2 < p ∧ p.Prime := by
    obtain ⟨large, _, prime⟩ :=
      (mem_ordinaryHeadPrimes_iff p).mp (mem_filter.mp (headSubset member)).1
    exact ⟨large, prime⟩
  have prime (p : ℕ) (member : p ∈ active) : p.Prime :=
    (mem_union.mp member).elim (fun h => (headPrime p h).2)
      (fun h => (switchedEligiblePrimes_spec (eligible (inTail p h))).2.2)
  have core := switchedPacket_mass_product first second selected selectedCommon (fun p member =>
    (by decide : 2 < 11).trans_le (switchedEligiblePrimes_spec (eligible member)).1)
  change switchedDivisorWeight first * switchedDivisorWeight second *
    (∏ p ∈ principal, ((p : ℝ) - 2)) * (∏ p ∈ selected, ((p : ℝ) - 3)) *
    (∏ p ∈ tail, ((p : ℝ) - 2)) = _ at core
  have headCancel := switchedWeight_cancel head (fun p member => (headPrime p member).1)
  rw [switchedPrimitiveProduct_card active prime]
  change _ * (∏ p ∈ head ∪ tail, ((p : ℝ) - 2)) = _
  rw [prod_union headDisjoint, ← core]
  calc
    _ = (switchedDivisorWeight head * (∏ p ∈ head, ((p : ℝ) - 2))) *
        (switchedDivisorWeight first * switchedDivisorWeight second *
          (∏ p ∈ principal, ((p : ℝ) - 2)) * (∏ p ∈ selected, ((p : ℝ) - 3)) *
          ∏ p ∈ tail, ((p : ℝ) - 2)) := by ring
    _ = _ := by rw [headCancel, one_mul]

#print axioms switchedPrimitiveProduct_card
#print axioms switchedHeadedPacket_mass_eq

end

end UnifiedSievePilot
