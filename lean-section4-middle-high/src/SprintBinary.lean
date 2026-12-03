import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.Ring.Parity
import Lean.Elab.Tactic.Omega

namespace UnifiedSievePilot

/-- The exact representation used for the published binary Goldbach input. -/
def IsSumOfTwoPrimes (n : ℕ) : Prop :=
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + q

/-- The finite binary Goldbach assertion through a natural-number bound. -/
def BinaryGoldbachUpTo (bound : ℕ) : Prop :=
  ∀ n : ℕ, 4 ≤ n → n ≤ bound → Even n → IsSumOfTwoPrimes n

/-- The bound of the computation of Oliveira e Silva, Herzog and Pardi. -/
def binaryGoldbachLimit : ℕ := 4 * 10 ^ 18

theorem four_isSumOfTwoPrimes : IsSumOfTwoPrimes 4 :=
  ⟨2, 2, Nat.prime_two, Nat.prime_two, rfl⟩

/-- The computation starts at 6. The endpoint 4 is proved directly. -/
theorem binaryGoldbachUpTo_of_evenBlock
    (bound : ℕ)
    (hverified : ∀ m : ℕ, 3 ≤ m → 2 * m ≤ bound → IsSumOfTwoPrimes (2 * m)) :
    BinaryGoldbachUpTo bound := by
  intro n hn hbound heven
  rcases heven with ⟨m, hm⟩
  have hn_eq : n = 2 * m := by omega
  by_cases hfour : n = 4
  · rw [hfour]
    exact four_isSumOfTwoPrimes
  · rw [hn_eq]
    exact hverified m (by omega) (by omega)

/-- Combine independently certified, half-open blocks of the half-indices.
For the published 10^12 blocks of integers the corresponding width in this
statement is 5 * 10^11. Compute each block's witness proof separately. -/
theorem binaryGoldbachUpTo_of_blocks
    {bound blockWidth : ℕ} (hwidth : 0 < blockWidth)
    (hblock : ∀ block : ℕ, block ≤ (bound / 2) / blockWidth →
      ∀ offset : ℕ, offset < blockWidth →
        3 ≤ block * blockWidth + offset → 2 * (block * blockWidth + offset) ≤ bound →
        IsSumOfTwoPrimes (2 * (block * blockWidth + offset))) :
    BinaryGoldbachUpTo bound := by
  apply binaryGoldbachUpTo_of_evenBlock
  intro m hm hbound
  have hlimit : m ≤ bound / 2 := by omega
  have hdiv : m / blockWidth ≤ (bound / 2) / blockWidth :=
    Nat.div_le_div_right hlimit
  have hparts : m / blockWidth * blockWidth + m % blockWidth = m := by
    simpa [Nat.mul_comm, Nat.add_comm] using Nat.mod_add_div m blockWidth
  have hchecked := hblock (m / blockWidth) hdiv (m % blockWidth) (Nat.mod_lt m hwidth)
    (by simpa only [hparts] using hm) (by simpa only [hparts] using hbound)
  simpa only [hparts] using hchecked

end UnifiedSievePilot

#print axioms UnifiedSievePilot.binaryGoldbachUpTo_of_evenBlock
#print axioms UnifiedSievePilot.binaryGoldbachUpTo_of_blocks
