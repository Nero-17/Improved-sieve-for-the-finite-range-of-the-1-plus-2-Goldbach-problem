import SprintTailDistributionSubsetMass

namespace UnifiedSievePilot

open Finset
open scoped BigOperators

noncomputable section

/-- Each ordered distinct predecessor pair contributes to the
second coefficient in the reciprocal generating series. -/
theorem centralOrdinary_orderedPairs_mass (primes : Finset ℕ) (weight : ℕ → ℝ)
    (nonnegative : ∀ p ∈ primes, 0 ≤ weight p) :
    (∑ larger ∈ primes, ∑ smaller ∈ primes.filter (· < larger), weight larger * weight smaller) ≤
      (∑ p ∈ primes, weight p)^2 / 2 := by
  classical
  let choices := primes.sigma fun larger => primes.filter (· < larger)
  let taking (pair : Σ _ : ℕ, ℕ) : Finset ℕ := {pair.1, pair.2}
  have inside : choices.image taking ⊆ primes.powersetCard 2 := by
    intro support member
    obtain ⟨⟨larger, smaller⟩, chosen, rfl⟩ := mem_image.mp member
    obtain ⟨inPrimes, inSmaller⟩ := mem_sigma.mp chosen
    obtain ⟨inPrime, order⟩ := mem_filter.mp inSmaller
    exact mem_powersetCard.mpr ⟨by simp only [taking, insert_subset_iff, singleton_subset_iff]; exact ⟨inPrimes, inPrime⟩,
      by simp [taking, card_insert_of_notMem, ne_of_gt order]⟩
  have injective : Set.InjOn taking (choices : Set (Σ _ : ℕ, ℕ)) := by
    rintro ⟨larger, smaller⟩ present ⟨otherLarge, otherSmall⟩ otherPresent equal
    have first := (mem_filter.mp (mem_sigma.mp present).2).2
    have second := (mem_filter.mp (mem_sigma.mp otherPresent).2).2
    change smaller < larger at first
    change otherSmall < otherLarge at second
    change ({larger, smaller} : Finset ℕ) = {otherLarge, otherSmall} at equal
    have firstIn : larger ∈ ({otherLarge, otherSmall} : Finset ℕ) := by rw [← equal]; simp
    have secondIn : otherLarge ∈ ({larger, smaller} : Finset ℕ) := by rw [equal]; simp
    simp only [mem_insert, mem_singleton] at firstIn secondIn
    have sameLarge : larger = otherLarge := by omega
    subst otherLarge
    have smallIn : smaller ∈ ({larger, otherSmall} : Finset ℕ) := by rw [← equal]; simp
    simp only [mem_insert, mem_singleton] at smallIn
    have sameSmall : smaller = otherSmall := by omega
    subst otherSmall
    rfl
  have summed := sum_le_sum_of_injOn taking injective inside
    (f := fun pair : Σ _ : ℕ, ℕ => weight pair.1 * weight pair.2)
    (g := fun support => ∏ p ∈ support, weight p)
    (fun pair member => by
      have order := (mem_filter.mp (mem_sigma.mp member).2).2
      have notMember : pair.1 ∉ ({pair.2} : Finset ℕ) := by
        simp only [mem_singleton]
        exact ne_of_gt order
      rw [show taking pair = insert pair.1 {pair.2} by rfl, prod_insert notMember, prod_singleton])
    (fun support member _ =>
      prod_nonneg (fun p hp => nonnegative p ((mem_powersetCard.mp member).1 hp)))
  unfold choices at summed
  rw [sum_sigma] at summed
  exact summed.trans (by simpa [Nat.factorial] using tail_subset_rank_mass_le primes weight nonnegative 2)

#print axioms centralOrdinary_orderedPairs_mass

end
end UnifiedSievePilot
