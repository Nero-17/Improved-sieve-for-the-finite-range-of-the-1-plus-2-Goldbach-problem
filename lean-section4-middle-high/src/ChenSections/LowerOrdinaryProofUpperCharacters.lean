import ChenSections.LowerOrdinaryProofCharacters

/-! The second-order upper sieve written in the mixed character basis.
The pair term uses ordered distinct primes and the factor one half. -/

namespace ChenSections.LowerOrdinaryProof

open SquarefreeCharacters PrimitiveCharacters
open scoped BigOperators Classical
noncomputable section

/-- An ordered sum over two distinct indices, with independent weights. -/
theorem off_diagonal_product {ι : Type*} [DecidableEq ι]
    (T : Finset ι) (f g : ι → ℂ) :
    (∑ p ∈ T, ∑ q ∈ T.erase p, f p * g q) =
      (∑ p ∈ T, f p) * (∑ q ∈ T, g q) - ∑ p ∈ T, f p * g p := by
  rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro p hp
  rw [← Finset.mul_sum, ← mul_sub, ← Finset.sum_erase_add T g hp]
  ring

def quadraticUpper (T : Finset ℕ) (f : ℕ → ℂ) : ℂ :=
  1 - ∑ p ∈ T, f p + ((∑ p ∈ T, f p)^2 - ∑ p ∈ T, (f p)^2)/2

/-- The coefficients of the empty, singleton, and two-prime primitive
tail conductors. -/
theorem quadratic_upper_centered (T : Finset ℕ) (g K : ℕ → ℂ) :
    quadraticUpper T (fun p => g p + K p) =
      quadraticUpper T g + (∑ p ∈ T, ((∑ r ∈ T, g r)-g p-1)*K p) +
        (∑ p ∈ T, ∑ q ∈ T.erase p, K p*K q)/2 := by
  rw [off_diagonal_product]
  have hsq (p : ℕ) : (g p + K p)^2 = (g p)^2 + 2*(g p*K p) + (K p)^2 := by ring
  have hlin (p : ℕ) : ((∑ r ∈ T, g r)-g p-1)*K p =
      (∑ r ∈ T, g r)*K p - g p*K p - K p := by ring
  simp only [quadraticUpper,Finset.sum_add_distrib,hsq,hlin,Finset.sum_sub_distrib,
    ← Finset.mul_sum,pow_two]
  ring

/-- The upper tail polynomial on the literal residue-class indicators. -/
theorem actual_upper_centered (T : Finset ℕ) (a b : ℤ) :
    quadraticUpper T (residueIndicator a b) =
      quadraticUpper T primeDensity +
        (∑ p ∈ T, ((∑ r ∈ T, primeDensity r)-primeDensity p-1)*
          (residueIndicator a b p-primeDensity p)) +
        (∑ p ∈ T, ∑ q ∈ T.erase p, (residueIndicator a b p-primeDensity p)*
          (residueIndicator a b q-primeDensity q))/2 := by
  simpa only [add_sub_cancel] using
    quadratic_upper_centered T primeDensity (fun p => residueIndicator a b p - primeDensity p)

def mixedConductorKernel (v : ℕ) (T : Finset ℕ) (a b : ℤ) : ℂ :=
  familyInner (((Finset.univ : Finset (DirichletCharacter ℂ v)) ×ˢ
    primitiveFamily (∏ p ∈ T, p)).image (glue v (∏ p ∈ T, p))) a b

/-- The exact projector for the full outer character family and each
chosen squarefree inner conductor. -/
theorem mixed_conductor_kernel {v : ℕ} [NeZero v] (T : Finset ℕ) (a b : ℤ)
    (hT : ∀ p ∈ T, Nat.Prime p) (hv : v.Coprime (∏ p ∈ T, p))
    (ha : IsCoprime a ((v * (∏ p ∈ T, p) : ℕ) : ℤ))
    (hb : IsCoprime b ((v * (∏ p ∈ T, p) : ℕ) : ℤ)) :
    mixedConductorKernel v T a b =
      residueIndicator a b v * ∏ p ∈ T, (residueIndicator a b p-primeDensity p) := by
  have h := mixedSquarefreeProjector (squarefree_prime_product T hT) hv a b ha hb
  rw [Nat.primeFactors_prod hT] at h
  exact h

/-- Expanding the exact head sieve with a fixed tail conductor gives
the actual mixed Fourier coefficient at every head subset. -/
theorem head_with_tail_conductor {v : ℕ} [NeZero v] (H E : Finset ℕ) (a b : ℤ)
    (hd : Disjoint H E) (hpr : ∀ p ∈ H ∪ E, Nat.Prime p)
    (hv : v.Coprime (∏ p ∈ H ∪ E, p))
    (ha : IsCoprime a ((v * (∏ p ∈ H ∪ E, p) : ℕ) : ℤ))
    (hb : IsCoprime b ((v * (∏ p ∈ H ∪ E, p) : ℕ) : ℤ)) :
    residueIndicator a b v * (if ∀ p ∈ H, ¬(p : ℤ) ∣ b-a then 1 else 0) *
      (∏ p ∈ E, (residueIndicator a b p-primeDensity p)) =
      ∑ S ∈ H.powerset, lowerConductorWeight H S * mixedConductorKernel v (S ∪ E) a b := by
  have hcop (x : ℤ) (hx : IsCoprime x ((v * (∏ p ∈ H ∪ E, p) : ℕ) : ℤ))
      {T : Finset ℕ} (hs : T ⊆ H ∪ E) :
      IsCoprime x ((v * (∏ p ∈ T, p) : ℕ) : ℤ) := by
    rw [Nat.cast_mul] at hx ⊢
    apply IsCoprime.mul_right hx.of_mul_right_left
    have hi := hx.of_mul_right_right
    rw [← Finset.prod_sdiff (f := fun p : ℕ => p) hs,Nat.cast_mul] at hi
    exact hi.of_mul_right_right
  have hsub : H ⊆ H ∪ E := Finset.subset_union_left
  have ha' := hcop a ha hsub
  have hb' := hcop b hb hsub
  rw [Nat.cast_mul] at ha' hb'
  rw [lower_primitive_kernel H a b (fun p hp => hpr p (hsub hp))
    ha'.of_mul_right_right hb'.of_mul_right_right, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro S hS
  have hs := Finset.mem_powerset.mp hS
  have hu : S ∪ E ⊆ H ∪ E := Finset.union_subset_union_left hs
  have hv' := Nat.coprime_prod_right_iff.mpr (fun p hp => Nat.coprime_prod_right_iff.mp hv p (hu hp))
  rw [mixed_conductor_kernel (S ∪ E) a b (fun p hp => hpr p (hu hp)) hv'
    (hcop a ha hu) (hcop b hb hu), Finset.prod_union (hd.mono_left hs)]
  have has := hcop a ha (hs.trans hsub)
  have hbs := hcop b hb (hs.trans hsub)
  rw [Nat.cast_mul] at has hbs
  have hprime (p : ℕ) (hp : p ∈ S) := hpr p (hsub (hs hp))
  rw [squarefreePrimitiveProjector (squarefree_prime_product S hprime) a b
    has.of_mul_right_right hbs.of_mul_right_right,Nat.primeFactors_prod hprime]
  unfold residueIndicator primeDensity
  ring

end
end ChenSections.LowerOrdinaryProof
