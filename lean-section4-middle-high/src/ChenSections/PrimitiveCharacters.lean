import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.MulChar.Lemmas
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Tactic

/-! The prime-conductor case of the primitive-character projector in section 2. -/

namespace ChenSections.PrimitiveCharacters

noncomputable section
open scoped Classical

/-- The actual finite family selected by Mathlib's conductor predicate. -/
def primitiveFamily (p : ℕ) : Finset (DirichletCharacter ℂ p) := by
  classical
  exact Finset.univ.filter DirichletCharacter.IsPrimitive

theorem primitive_iff_nonprincipal {p : ℕ} [hp : Fact p.Prime] (χ : DirichletCharacter ℂ p) :
    χ.IsPrimitive ↔ χ ≠ 1 := by
  rw [DirichletCharacter.isPrimitive_def]
  constructor
  · intro he h₁
    rw [(χ.eq_one_iff_conductor_eq_one).mp h₁] at he
    exact hp.out.ne_one he.symm
  · intro hχ
    rcases (Nat.dvd_prime hp.out).mp χ.conductor_dvd_level with h | h
    · exact False.elim (hχ (χ.eq_one_iff_conductor_eq_one.mpr h))
    · exact h

theorem primitiveFamily_eq_erase (p : ℕ) [Fact p.Prime] :
    primitiveFamily p = Finset.univ.erase (1 : DirichletCharacter ℂ p) := by
  classical
  ext χ
  simp [primitiveFamily, primitive_iff_nonprincipal]

theorem primitiveFamily_card (p : ℕ) [hp : Fact p.Prime] :
    (primitiveFamily p).card = p-2 := by
  classical
  rw [primitiveFamily_eq_erase, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    ← Nat.card_eq_fintype_card, DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity,
    Nat.totient_prime hp.out]
  omega

private theorem star_value {p : ℕ} [Fact p.Prime] (χ : DirichletCharacter ℂ p) (a : ZMod p) :
    star (χ a) = χ a⁻¹ := by
  rw [← MulChar.star_apply, MulChar.star_eq_inv, MulChar.inv_apply']

/-- Character inner product with the prime-modulus primitive family. The summands
are actual complex character values with conjugation, with the manuscript's
normalizing factor 1/φ(p). -/
theorem primePrimitiveInner {p : ℕ} [hp : Fact p.Prime] (a b : ZMod p)
    (ha : IsUnit a) (hb : IsUnit b) :
    (∑ χ ∈ primitiveFamily p, star (χ a) * χ b) / ((p : ℂ)-1) =
      (if a = b then 1 else 0) - 1 / ((p : ℂ)-1) := by
  classical
  rw [primitiveFamily_eq_erase]
  simp_rw [star_value]
  have ht := DirichletCharacter.sum_char_inv_mul_char_eq ℂ ha b
  have hs := Finset.sum_erase_add Finset.univ
    (fun χ : DirichletCharacter ℂ p => χ a⁻¹ * χ b) (Finset.mem_univ 1)
  rw [ht, Nat.totient_prime hp.out, Nat.cast_sub hp.out.one_le, Nat.cast_one] at hs
  rw [MulChar.one_apply ha.inv, MulChar.one_apply hb, mul_one] at hs
  have hd : (p : ℂ) - 1 ≠ 0 := by
    exact sub_ne_zero.mpr (by exact_mod_cast hp.out.ne_one)
  rw [eq_sub_of_add_eq hs, sub_div]
  split_ifs <;> simp [hd]

/-- The integer-difference form, as used for two primes in a window. -/
theorem primePrimitiveDifference {p : ℕ} [Fact p.Prime] (a b : ℤ)
    (ha : ¬ (p : ℤ) ∣ a) (hb : ¬ (p : ℤ) ∣ b) :
    (∑ χ ∈ primitiveFamily p, star (χ (a : ZMod p)) * χ (b : ZMod p)) / ((p : ℂ)-1) =
      (if (p : ℤ) ∣ b-a then 1 else 0) - 1 / ((p : ℂ)-1) := by
  have hau : IsUnit (a : ZMod p) :=
    isUnit_iff_ne_zero.mpr (mt (ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp ha)
  have hbu : IsUnit (b : ZMod p) :=
    isUnit_iff_ne_zero.mpr (mt (ZMod.intCast_zmod_eq_zero_iff_dvd b p).mp hb)
  rw [primePrimitiveInner _ _ hau hbu]
  simp only [ZMod.intCast_eq_intCast_iff_dvd_sub]

/-- Expanding a weighted prime-conductor mean square into its exact matrix.
Inputs may repeat the same residue, and the coefficients may be complex. -/
theorem primePrimitiveMeanSquare {ι : Type*} {p : ℕ} [Fact p.Prime]
    (window : Finset ι) (residue : ι → ZMod p) (weight : ι → ℂ)
    (hunit : ∀ i ∈ window, IsUnit (residue i)) :
    (∑ χ ∈ primitiveFamily p,
      star (∑ i ∈ window, weight i * χ (residue i)) *
        (∑ i ∈ window, weight i * χ (residue i))) / ((p : ℂ) - 1) =
    ∑ i ∈ window, ∑ j ∈ window, (star (weight i) * weight j) *
      ((if residue i = residue j then 1 else 0) - 1 / ((p : ℂ) - 1)) := by
  classical
  have swap (f : ι → ι → DirichletCharacter ℂ p → ℂ) :
      (∑ χ ∈ primitiveFamily p, ∑ i ∈ window, ∑ j ∈ window, f i j χ) =
      ∑ i ∈ window, ∑ j ∈ window, ∑ χ ∈ primitiveFamily p, f i j χ := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
  calc
    _ = (∑ χ ∈ primitiveFamily p, ∑ i ∈ window, ∑ j ∈ window,
        (star (weight i) * weight j) * (star (χ (residue i)) * χ (residue j))) /
        ((p : ℂ) - 1) := by
      congr 1
      apply Finset.sum_congr rfl
      intro χ _
      rw [star_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [star_mul]
      ring
    _ = _ := by
      rw [swap, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro j hj
      rw [← Finset.mul_sum, mul_div_assoc, primePrimitiveInner _ _ (hunit i hi) (hunit j hj)]

/-- Real squared norms of the character sums, in the same normalization. -/
theorem primePrimitiveMeanSquare_norm {ι : Type*} {p : ℕ} [Fact p.Prime]
    (window : Finset ι) (residue : ι → ZMod p) (weight : ι → ℂ)
    (hunit : ∀ i ∈ window, IsUnit (residue i)) :
    (∑ χ ∈ primitiveFamily p, ‖∑ i ∈ window, weight i * χ (residue i)‖^2) / ((p : ℝ)-1) =
      (∑ i ∈ window, ∑ j ∈ window, (star (weight i) * weight j) *
        ((if residue i = residue j then 1 else 0) - 1 / ((p : ℂ)-1))).re := by
  have hnorm (z : ℂ) : star z * z = ((‖z‖^2 : ℝ) : ℂ) := by
    rw [mul_comm, Complex.sq_norm]
    exact Complex.mul_conj z
  have he := primePrimitiveMeanSquare window residue weight hunit
  simp_rw [hnorm] at he
  apply_fun Complex.re at he
  simpa only [← Complex.ofReal_sum, ← Complex.ofReal_one, ← Complex.ofReal_natCast,
    ← Complex.ofReal_sub, ← Complex.ofReal_div, Complex.ofReal_re] using he

end
end ChenSections.PrimitiveCharacters

