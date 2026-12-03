import ChenSections.PrimitiveCharacters
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.GCD.BigOperators

/-! Coprime conductor gluing for the primitive character projector of §2. -/

namespace ChenSections.SquarefreeCharacters

open DirichletCharacter
open ChenSections.PrimitiveCharacters
open scoped Classical

noncomputable section

/-- Inflate the two characters to the common level and multiply there. -/
def glue (m n : ℕ) : DirichletCharacter ℂ m × DirichletCharacter ℂ n →*
    DirichletCharacter ℂ (m*n) where
  toFun x := changeLevel (dvd_mul_right m n) x.1 * changeLevel (dvd_mul_left n m) x.2
  map_one' := by simp
  map_mul' x y := by simp [mul_mul_mul_comm]

private theorem leftConductorDvd {k : ℕ} [NeZero k] (χ ψ : DirichletCharacter ℂ k)
    (hc : χ.conductor.Coprime ψ.conductor) : χ.conductor ∣ (χ*ψ).conductor := by
  have hd := conductor_mul_dvd_lcm_conductor (χ*ψ) ψ⁻¹
  simp only [mul_assoc, mul_inv_cancel, mul_one, conductor_inv] at hd
  apply hc.dvd_mul_right.mp
  exact hd.trans (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))

theorem conductor_mul_of_coprime {k : ℕ} [NeZero k] (χ ψ : DirichletCharacter ℂ k)
    (hc : χ.conductor.Coprime ψ.conductor) :
    (χ*ψ).conductor = χ.conductor * ψ.conductor := by
  apply Nat.dvd_antisymm
  · rw [← hc.lcm_eq_mul]
    exact conductor_mul_dvd_lcm_conductor χ ψ
  · rw [← hc.lcm_eq_mul]
    exact Nat.lcm_dvd (leftConductorDvd χ ψ hc)
      (by simpa only [mul_comm ψ χ] using leftConductorDvd ψ χ hc.symm)

/-- The conductor of the glued character at any two positive coprime levels. -/
theorem conductor_glue {m n : ℕ} [NeZero m] [NeZero n] (hc : m.Coprime n)
    (χ : DirichletCharacter ℂ m) (ψ : DirichletCharacter ℂ n) :
    (glue m n (χ,ψ)).conductor = χ.conductor * ψ.conductor := by
  change (changeLevel _ χ * changeLevel _ ψ).conductor = _
  rw [conductor_mul_of_coprime, conductor_changeLevel, conductor_changeLevel]
  simp only [conductor_changeLevel]
  exact (hc.of_dvd_left χ.conductor_dvd_level).of_dvd_right ψ.conductor_dvd_level

/-- Primitivity at the product level is equivalent to primitivity at both levels. -/
theorem glue_isPrimitive_iff {m n : ℕ} [NeZero m] [NeZero n] (hc : m.Coprime n)
    (χ : DirichletCharacter ℂ m) (ψ : DirichletCharacter ℂ n) :
    (glue m n (χ,ψ)).IsPrimitive ↔ χ.IsPrimitive ∧ ψ.IsPrimitive := by
  simp only [isPrimitive_def, conductor_glue hc]
  constructor
  · intro he
    have hm := Nat.pos_of_ne_zero (NeZero.ne m)
    have hn := Nat.pos_of_ne_zero (NeZero.ne n)
    have hχ := Nat.le_of_dvd hm χ.conductor_dvd_level
    have hψ := Nat.le_of_dvd hn ψ.conductor_dvd_level
    have heχ : χ.conductor = m := by
      by_contra h
      have hlt := (Nat.mul_le_mul_left χ.conductor hψ).trans_lt
        (Nat.mul_lt_mul_of_pos_right (lt_of_le_of_ne hχ h) hn)
      omega
    refine ⟨heχ, ?_⟩
    rw [heχ] at he
    exact Nat.eq_of_mul_eq_mul_left hm he
  · rintro ⟨h, h'⟩
    rw [h,h']

/-- Coprime-level CRT directly on Mathlib's Dirichlet character groups. -/
theorem glue_bijective {m n : ℕ} [NeZero m] [NeZero n] (hc : m.Coprime n) :
    Function.Bijective (glue m n) := by
  apply (Fintype.bijective_iff_injective_and_card _).2
  constructor
  · intro a b hab
    have he : glue m n (a * b⁻¹) = 1 := by rw [map_mul, map_inv, hab, mul_inv_cancel]
    have hc' := conductor_glue hc (a*b⁻¹).1 (a*b⁻¹).2
    rw [show ((a*b⁻¹).1, (a*b⁻¹).2) = a*b⁻¹ from rfl, he, conductor_one] at hc'
    have hleft : (a*b⁻¹).1.conductor ∣ 1 := hc' ▸ dvd_mul_right _ _
    have hright : (a*b⁻¹).2.conductor ∣ 1 := hc' ▸ dvd_mul_left _ _
    apply mul_inv_eq_one.mp
    exact Prod.ext ((a*b⁻¹).1.eq_one_iff_conductor_eq_one.mpr (Nat.eq_one_of_dvd_one hleft))
      ((a*b⁻¹).2.eq_one_iff_conductor_eq_one.mpr (Nat.eq_one_of_dvd_one hright))
  · rw [Fintype.card_prod]
    simp only [← Nat.card_eq_fintype_card,
      card_eq_totient_of_hasEnoughRootsOfUnity, Nat.totient_mul hc]


private theorem mem_primitiveFamily_iff {n : ℕ} (χ : DirichletCharacter ℂ n) :
    χ ∈ primitiveFamily n ↔ χ.IsPrimitive := by simp [primitiveFamily]

/-- The CRT map carries precisely the product of the two primitive families
onto all primitive characters of the product level. -/
theorem primitiveFamily_image {m n : ℕ} [NeZero m] [NeZero n] (hc : m.Coprime n) :
    ((primitiveFamily m) ×ˢ (primitiveFamily n)).image (glue m n) =
      primitiveFamily (m*n) := by
  classical
  ext χ
  constructor
  · rintro h
    obtain ⟨⟨ξ,η⟩, hξη, rfl⟩ := Finset.mem_image.mp h
    simp only [Finset.mem_product, mem_primitiveFamily_iff] at hξη
    exact (mem_primitiveFamily_iff _).2 ((glue_isPrimitive_iff hc ξ η).2 hξη)
  · obtain ⟨⟨ξ,η⟩,rfl⟩ := (glue_bijective hc).surjective χ
    intro h
    have hξη := (glue_isPrimitive_iff hc ξ η).1 ((mem_primitiveFamily_iff _).1 h)
    exact Finset.mem_image.mpr ⟨(ξ,η), Finset.mem_product.mpr
      ⟨(mem_primitiveFamily_iff _).2 hξη.1,(mem_primitiveFamily_iff _).2 hξη.2⟩,rfl⟩

theorem glue_apply {m n : ℕ} (χ : DirichletCharacter ℂ m) (ψ : DirichletCharacter ℂ n)
    (a : ℤ) (ha : IsCoprime a ((m*n : ℕ) : ℤ)) :
    glue m n (χ,ψ) (a : ZMod (m*n)) = χ (a : ZMod m) * ψ (a : ZMod n) := by
  change ((changeLevel (dvd_mul_right m n) χ * changeLevel (dvd_mul_left n m) ψ) :
    DirichletCharacter ℂ (m*n)) (a : ZMod (m*n)) = _
  rw [MulChar.mul_apply, changeLevel_eq_cast_of_dvd' χ _ ha, changeLevel_eq_cast_of_dvd' ψ _ ha]

/-- The normalized projector on the actual primitive-character family. -/
def primitiveInner (m : ℕ) (a b : ℤ) : ℂ :=
  (∑ χ ∈ primitiveFamily m, star (χ (a : ZMod m)) * χ (b : ZMod m)) / (m.totient : ℂ)

/-- The same normalized inner product on a specified family at level n. -/
def familyInner {n : ℕ} (family : Finset (DirichletCharacter ℂ n)) (a b : ℤ) : ℂ :=
  (∑ χ ∈ family, star (χ (a : ZMod n)) * χ (b : ZMod n)) / (n.totient : ℂ)

theorem familyInner_glue {m n : ℕ} [NeZero m] [NeZero n] (hc : m.Coprime n)
    (left : Finset (DirichletCharacter ℂ m)) (right : Finset (DirichletCharacter ℂ n)) (a b : ℤ)
    (ha : IsCoprime a ((m*n : ℕ) : ℤ)) (hb : IsCoprime b ((m*n : ℕ) : ℤ)) :
    familyInner ((left ×ˢ right).image (glue m n)) a b = familyInner left a b * familyInner right a b := by
  unfold familyInner
  rw [Finset.sum_image
    (fun _ _ _ _ h => (glue_bijective hc).injective h), Finset.sum_product]
  simp only [glue_apply _ _ a ha, glue_apply _ _ b hb, star_mul,
    Nat.totient_mul hc, Nat.cast_mul]
  rw [div_mul_div_comm]
  congr 1
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro ξ _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro η _
  ring

theorem primitiveInner_mul {m n : ℕ} [NeZero m] [NeZero n] (hc : m.Coprime n) (a b : ℤ)
    (ha : IsCoprime a ((m*n : ℕ) : ℤ)) (hb : IsCoprime b ((m*n : ℕ) : ℤ)) :
    primitiveInner (m*n) a b = primitiveInner m a b * primitiveInner n a b := by
  change familyInner (primitiveFamily _) _ _ = _
  rw [← primitiveFamily_image hc]
  exact familyInner_glue hc _ _ a b ha hb

private theorem primitiveInner_prime {p : ℕ} [hp : Fact p.Prime] (a b : ℤ)
    (ha : IsCoprime a (p : ℤ)) (hb : IsCoprime b (p : ℤ)) :
    primitiveInner p a b = (if (p : ℤ) ∣ b-a then 1 else 0) - 1 / ((p : ℂ)-1) := by
  have hau : IsUnit (a : ZMod p) := (ZMod.unitOfIsCoprime a ha).isUnit
  have hbu : IsUnit (b : ZMod p) := (ZMod.unitOfIsCoprime b hb).isUnit
  unfold primitiveInner
  rw [Nat.totient_prime hp.out, Nat.cast_sub hp.out.one_le, Nat.cast_one,
    primePrimitiveInner _ _ hau hbu]
  simp only [ZMod.intCast_eq_intCast_iff_dvd_sub]

private theorem primitiveInner_one (a b : ℤ) : primitiveInner 1 a b = 1 := by
  have hf : primitiveFamily 1 = {1} := by
    ext χ
    rw [level_one χ]
    simp [mem_primitiveFamily_iff, isPrimitive_one_level_one]
  simp [primitiveInner, hf, Subsingleton.elim (a : ZMod 1) 1, Subsingleton.elim (b : ZMod 1) 1]

private theorem primitiveInner_prime_product (primes : Finset ℕ) (a b : ℤ) :
    (∀ p ∈ primes, p.Prime) →
    IsCoprime a ((∏ p ∈ primes, p : ℕ) : ℤ) →
    IsCoprime b ((∏ p ∈ primes, p : ℕ) : ℤ) →
    primitiveInner (∏ p ∈ primes, p) a b =
      ∏ p ∈ primes, ((if (p : ℤ) ∣ b-a then 1 else 0) - 1 / ((p : ℂ)-1)) := by
  classical
  induction primes using Finset.induction_on with
  | empty => simp [primitiveInner_one]
  | @insert p primes hp ih =>
    intro hprime ha hb
    have hs : ∀ q ∈ primes, q.Prime := fun q hq => hprime q (Finset.mem_insert_of_mem hq)
    let : Fact p.Prime := ⟨hprime p (Finset.mem_insert_self _ _)⟩
    let : NeZero (∏ q ∈ primes, q) := ⟨Finset.prod_ne_zero_iff.mpr fun q hq => (hs q hq).ne_zero⟩
    have hc : p.Coprime (∏ q ∈ primes, q) :=
      Nat.coprime_prod_right_iff.mpr fun q hq =>
        (Nat.coprime_primes Fact.out (hs q hq)).2 (fun he => hp (he ▸ hq))
    rw [Finset.prod_insert hp] at ha hb
    rw [Finset.prod_insert hp, Finset.prod_insert hp, primitiveInner_mul hc a b ha hb]
    rw [Nat.cast_mul] at ha hb
    rw [primitiveInner_prime a b ha.of_mul_right_left hb.of_mul_right_left,
      ih hs ha.of_mul_right_right hb.of_mul_right_right]

/-- The complete primitive-character projector over any squarefree conductor.
The integer columns are coprime to the conductor and may have arbitrary sign. -/
theorem squarefreePrimitiveProjector {n : ℕ} (hn : Squarefree n) (a b : ℤ)
    (ha : IsCoprime a (n : ℤ)) (hb : IsCoprime b (n : ℤ)) :
    primitiveInner n a b =
      ∏ p ∈ n.primeFactors, ((if (p : ℤ) ∣ b-a then 1 else 0) - 1 / ((p : ℂ)-1)) := by
  have prod := Nat.prod_primeFactors_of_squarefree hn
  have hp := primitiveInner_prime_product n.primeFactors a b
    (fun p h => Nat.prime_of_mem_primeFactors h)
  simpa only [prod] using hp (by simpa only [prod] using ha) (by simpa only [prod] using hb)


/-- The full character family selects a single residue class at every
positive level, including a composite level. -/
theorem allCharactersInner {n : ℕ} [NeZero n] (a b : ℤ) (ha : IsCoprime a (n : ℤ)) :
    familyInner (Finset.univ : Finset (DirichletCharacter ℂ n)) a b =
      if (n : ℤ) ∣ b-a then 1 else 0 := by
  have hau : IsUnit (a : ZMod n) := (ZMod.unitOfIsCoprime a ha).isUnit
  have hv (χ : DirichletCharacter ℂ n) : star (χ (a : ZMod n)) = χ (a : ZMod n)⁻¹ := by
    rw [← MulChar.star_apply, MulChar.star_eq_inv, MulChar.inv_apply_eq_inv']
    have hm : χ (a : ZMod n) * χ (a : ZMod n)⁻¹ = 1 := by
      rw [← map_mul, ZMod.mul_inv_of_unit _ hau, map_one]
    have hne : χ (a : ZMod n) ≠ 0 := by intro hh; simp [hh] at hm
    calc
      _ = (χ (a : ZMod n))⁻¹ * (χ (a : ZMod n) * χ (a : ZMod n)⁻¹) := by rw [hm, mul_one]
      _ = _ := by rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
  unfold familyInner
  simp_rw [hv]
  rw [sum_char_inv_mul_char_eq ℂ hau]
  simp only [ZMod.intCast_eq_intCast_iff_dvd_sub]
  have hn : (n.totient : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))).ne'
  split_ifs <;> simp [hn]

/-- Equation (shared-orthogonality) of §2: all characters at level v,
primitive characters at squarefree level u, and weight 1/φ(vu) for
each character. The two tested integers are coprime to vu. -/
theorem mixedSquarefreeProjector {v u : ℕ} [NeZero v] (hu : Squarefree u)
    (hvu : v.Coprime u) (a b : ℤ) (ha : IsCoprime a ((v*u : ℕ) : ℤ))
    (hb : IsCoprime b ((v*u : ℕ) : ℤ)) :
    familyInner (((Finset.univ : Finset (DirichletCharacter ℂ v)) ×ˢ primitiveFamily u).image
       (glue v u)) a b =
      (if (v : ℤ) ∣ b-a then 1 else 0) *
        ∏ p ∈ u.primeFactors, ((if (p : ℤ) ∣ b-a then 1 else 0) - 1 / ((p : ℂ)-1)) := by
  let : NeZero u := ⟨hu.ne_zero⟩
  rw [familyInner_glue hvu _ _ a b ha hb]
  rw [Nat.cast_mul] at ha hb
  change familyInner Finset.univ a b * primitiveInner u a b = _
  rw [allCharactersInner a b ha.of_mul_right_left,
    squarefreePrimitiveProjector hu a b ha.of_mul_right_right hb.of_mul_right_right]

end
end ChenSections.SquarefreeCharacters

