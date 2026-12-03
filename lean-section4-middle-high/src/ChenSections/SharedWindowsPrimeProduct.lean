import ChenSections.SquarefreeCharacters

namespace ChenSections.SharedWindows

open Finset ChenSections.SquarefreeCharacters

theorem squarefree_prime_product (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    Squarefree (∏ p ∈ s, p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hps ih =>
    have hp := hs p (mem_insert_self _ _)
    have hs' : ∀ q ∈ s, q.Prime := fun q h => hs q (mem_insert_of_mem h)
    have hc : p.Coprime (∏ q ∈ s, q) := Nat.coprime_prod_right_iff.mpr fun q hq =>
      (Nat.coprime_primes hp (hs' q hq)).mpr fun he => hps (he ▸ hq)
    rw [prod_insert hps, Nat.squarefree_mul hc]
    exact ⟨hp.squarefree, ih hs'⟩

/-- Primitive-character projector on an explicitly selected finite set
of distinct primes, as used in both conductor sums of Section 2. -/
theorem primitiveInner_prime_product (s : Finset ℕ) (a b : ℤ) (hs : ∀ p ∈ s, p.Prime)
    (ha : IsCoprime a ((∏ p ∈ s, p : ℕ) : ℤ)) (hb : IsCoprime b ((∏ p ∈ s, p : ℕ) : ℤ)) :
    primitiveInner (∏ p ∈ s, p) a b =
      ∏ p ∈ s, ((if (p:ℤ) ∣ b-a then 1 else 0) - 1/((p:ℂ)-1)) := by
  simpa only [Nat.primeFactors_prod hs] using squarefreePrimitiveProjector
    (squarefree_prime_product s hs) a b ha hb

end ChenSections.SharedWindows
