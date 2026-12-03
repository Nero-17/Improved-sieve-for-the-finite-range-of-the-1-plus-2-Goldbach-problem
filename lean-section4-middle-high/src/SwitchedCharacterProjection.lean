import SwitchedMajorant
import ChenSections.SharedWindowsPrimeProduct
import Mathlib.NumberTheory.DirichletCharacter.Bounds

namespace UnifiedSievePilot

open Finset DirichletCharacter ChenSections.SquarefreeCharacters ChenSections.PrimitiveCharacters
open scoped BigOperators Classical

noncomputable section

/- Port of the generic, radius-independent primitive projection from the
   earlier MiddleRevisedCentralSelbergDecomposition proof. -/
private theorem product_coprime_iff {primes : Finset ℕ} {m : ℕ}
    (prime : ∀ p ∈ primes, p.Prime) :
    m.Coprime (∏ p ∈ primes, p) ↔ ∀ p ∈ primes, ¬ p ∣ m := by
  rw [Nat.coprime_prod_right_iff]
  exact forall_congr' (fun p => forall_congr' fun member =>
    Nat.coprime_comm.trans (prime p member).coprime_iff_not_dvd)

private theorem product_totient {primes : Finset ℕ} (prime : ∀ p ∈ primes, p.Prime) :
    (((∏ p ∈ primes, p : ℕ).totient : ℕ) : ℂ) = ∏ p ∈ primes, ((p : ℂ) - 1) := by
  induction primes using Finset.induction_on with
  | empty => simp
  | @insert p rest outside previous =>
    have head := prime p (mem_insert_self _ _)
    have tail (q : ℕ) (member : q ∈ rest) := prime q (mem_insert_of_mem member)
    have coprime : p.Coprime (∏ q ∈ rest, q) := by
      exact Nat.coprime_prod_right_iff.mpr fun q member =>
        (Nat.coprime_primes head (tail q member)).mpr (fun equal => outside (equal ▸ member))
    rw [prod_insert outside, Nat.totient_mul coprime, Nat.totient_prime head, Nat.cast_mul,
      Nat.cast_sub head.one_le, Nat.cast_one, prod_insert outside, previous tail]

private theorem selberg_difference_dvd {p N m : ℕ} (ordered : m ≤ N) :
    (p : ℤ) ∣ (m : ℤ) - N ↔ p ∣ N - m := by
  rw [← dvd_neg, neg_sub, ← Nat.cast_sub ordered]
  exact Int.natCast_dvd_natCast

private theorem complex_ofReal_ite {condition : Prop} [Decidable condition] (x y : ℝ) :
    ((if condition then x else y : ℝ) : ℂ) = if condition then (x : ℂ) else (y : ℂ) := by
  split_ifs <;> rfl

/-- The exact primitive expansion of the product of the active local Selberg
polynomials, including the zero value at a nonunit. -/
theorem switchedCenteredProduct_eq_primitive {N m : ℕ} (primes : Finset ℕ)
    (ordered : m ≤ N) (prime : ∀ p ∈ primes, p.Prime) (unitN : ∀ p ∈ primes, ¬ p ∣ N) :
    ((∏ p ∈ primes, switchedCenteredFactor N m p : ℝ) : ℂ) =
      (-1 : ℂ) ^ primes.card *
        ∑ χ ∈ primitiveFamily (∏ p ∈ primes, p), star (χ N) * χ m := by
  by_cases unitM : m.Coprime (∏ p ∈ primes, p)
  · have coprimeN := (product_coprime_iff prime).mpr unitN
    have projector := ChenSections.SharedWindows.primitiveInner_prime_product primes (N : ℤ) (m : ℤ) prime
      (Nat.isCoprime_iff_coprime.mpr coprimeN) (Nat.isCoprime_iff_coprime.mpr unitM)
    rw [primitiveInner] at projector
    simp only [Int.cast_natCast, selberg_difference_dvd ordered] at projector
    have totientNe : (((∏ p ∈ primes, p : ℕ).totient : ℕ) : ℂ) ≠ 0 := by
      exact_mod_cast (Nat.totient_pos.mpr (prod_pos fun p member => (prime p member).pos)).ne'
    have characterSum := (div_eq_iff totientNe).mp projector
    rw [Complex.ofReal_prod, characterSum, product_totient prime, ← prod_const, ← prod_mul_distrib,
      ← prod_mul_distrib]
    apply prod_congr rfl
    intro p member
    have nonunit := (product_coprime_iff prime).mp unitM p member
    have denominator : (p : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (prime p member).ne_one)
    simp only [switchedCenteredFactor, ite_eq_right nonunit, Complex.ofReal_sub,
      Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_one, complex_ofReal_ite, Complex.ofReal_zero]
    field_simp [denominator]
    ring
  · have someNonunit : ∃ p ∈ primes, p ∣ m := by
      simpa only [product_coprime_iff prime, not_forall, not_not, exists_prop] using unitM
    obtain ⟨p, member, divides⟩ := someNonunit
    rw [prod_eq_zero member (show switchedCenteredFactor N m p = 0 by simp [switchedCenteredFactor, divides]),
      Complex.ofReal_zero]
    have nonunit : ¬ IsUnit (m : ZMod (∏ p ∈ primes, p)) :=
      fun h => unitM ((ZMod.isUnit_iff_coprime _ _).mp h)
    symm
    rw [sum_eq_zero (fun χ _ => by rw [MulChar.map_nonunit χ nonunit, mul_zero]), mul_zero]

#print axioms switchedCenteredProduct_eq_primitive

end

end UnifiedSievePilot