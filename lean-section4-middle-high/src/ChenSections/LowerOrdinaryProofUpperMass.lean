import ChenSections.LowerOrdinaryProofUpperCharacters

/-! Absolute masses of the mixed character coefficients, before the
numerical real-variable row bounds are applied. -/

namespace ChenSections.LowerOrdinaryProof

open SquarefreeCharacters PrimitiveCharacters
open scoped BigOperators Classical
noncomputable section

/-- A fixed tail conductor contributes its survival mass in addition to
the common mass of every head conductor. -/
theorem head_tail_mass (H S E : Finset ℕ) (hs : S ⊆ H) (hd : Disjoint H E)
    (hp : ∀ p ∈ H ∪ E, Nat.Prime p ∧ 2 < p) :
    ‖lowerConductorWeight H S‖ *
        (((primitiveFamily (∏ p ∈ S ∪ E, p)).card : ℝ) / ((∏ p ∈ S ∪ E, p : ℕ).totient : ℝ)) =
      (∏ p ∈ H, (1-1/((p : ℝ)-1))) * ∏ p ∈ E, (1-1/((p : ℝ)-1)) := by
  have hpr (p : ℕ) (h : p ∈ S ∪ E) : p.Prime :=
    (hp p (Finset.union_subset_union_left hs h)).1
  have hH (p : ℕ) (h : p ∈ H) := hp p (Finset.mem_union_left _ h)
  have hm := exact_mass_per_conductor H S hs hH
  rw [primitive_family_mass S (fun p h => (hH p (hs h)).1)] at hm
  rw [primitive_family_mass (S ∪ E) hpr, Finset.prod_union (hd.mono_left hs), ← mul_assoc,hm]

/-- If the average norm over all outer characters is bounded for every
inner primitive character, the actual complex Fourier term is bounded
by this average times the exact head and tail survival masses. -/
theorem mixed_character_triangle {v : ℕ} [NeZero v] (H S E : Finset ℕ)
    (hs : S ⊆ H) (hd : Disjoint H E) (hp : ∀ p ∈ H ∪ E, Nat.Prime p ∧ 2 < p)
    (hv : v.Coprime (∏ p ∈ S ∪ E, p))
    (z : DirichletCharacter ℂ (v * (∏ p ∈ S ∪ E, p)) → ℂ) (B : ℝ)
    (havg : ∀ χ ∈ primitiveFamily (∏ p ∈ S ∪ E, p),
      (∑ ξ : DirichletCharacter ℂ v, ‖z (glue v (∏ p ∈ S ∪ E, p) (ξ,χ))‖) ≤ (v.totient : ℝ)*B) :
    ‖lowerConductorWeight H S *
      ((∑ χ ∈ (((Finset.univ : Finset (DirichletCharacter ℂ v)) ×ˢ primitiveFamily (∏ p ∈ S ∪ E, p)).image
          (glue v (∏ p ∈ S ∪ E, p))), z χ) / ((v * (∏ p ∈ S ∪ E, p) : ℕ).totient : ℂ))‖ ≤
      ((∏ p ∈ H, (1-1/((p : ℝ)-1))) * ∏ p ∈ E, (1-1/((p : ℝ)-1)))*B := by
  let u := ∏ p ∈ S ∪ E, p
  have hu := squarefree_prime_product (S ∪ E)
    (fun p h => (hp p (Finset.union_subset_union_left hs h)).1)
  let : NeZero u := ⟨hu.ne_zero⟩
  have hv' : v.Coprime u := hv
  have hnorm : ‖∑ ξχ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ v)) ×ˢ primitiveFamily u).image
        (glue v u), z ξχ‖ ≤ ((primitiveFamily u).card : ℝ) * ((v.totient : ℝ)*B) := by
    rw [Finset.sum_image (fun _ _ _ _ h => (glue_bijective hv').injective h), Finset.sum_product,Finset.sum_comm]
    apply (norm_sum_le _ _).trans
    have h := Finset.sum_le_sum (s := primitiveFamily u) (fun χ hχ =>
      (norm_sum_le _ _).trans (havg χ hχ))
    simpa only [Finset.sum_const,nsmul_eq_mul] using h
  change ‖lowerConductorWeight H S * (_ / ((v*u).totient : ℂ))‖ ≤ _
  rw [norm_mul,norm_div,Complex.norm_natCast,Nat.totient_mul hv',Nat.cast_mul]
  have hvpos : (0 : ℝ) < v.totient := by exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne v))
  have hn : 0 ≤ (v.totient : ℝ)*(u.totient : ℝ) := by positivity
  apply (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hnorm hn) (norm_nonneg _)).trans_eq
  rw [← head_tail_mass H S E hs hd hp]
  change _ = (‖lowerConductorWeight H S‖ * (((primitiveFamily u).card : ℝ)/(u.totient : ℝ))) * B
  field_simp [hvpos.ne', show (u.totient : ℝ) ≠ 0 by exact_mod_cast (Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne u))).ne']

end
end ChenSections.LowerOrdinaryProof
