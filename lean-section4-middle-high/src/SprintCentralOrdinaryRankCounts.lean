import SprintCentralOrdinaryOddCount
import SprintCentralOrdinaryPrimeWindow
import SprintTailDistributionMarkedFive

namespace UnifiedSievePilot

open Finset Real ChenSections
open scoped Classical BigOperators

noncomputable section

private theorem centralOdd_small_product_count (primes : Finset ℕ)
    {cutoff : ℝ} {minPairs : ℕ}
    (allPrime : ∀ p ∈ primes, p.Prime) :
    (((tailOddProducts primes cutoff minPairs).filter (fun block : Finset ℕ =>
      (∏ p ∈ block, (p : ℝ)) ≤ sqrt cutoff)).card : ℝ) ≤ sqrt cutoff := by
  let small := (tailOddProducts primes cutoff minPairs).filter (fun block : Finset ℕ =>
    (∏ p ∈ block, (p : ℝ)) ≤ sqrt cutoff)
  let product (block : Finset ℕ) : ℕ := ∏ p ∈ block, p
  have primeFactor (block : Finset ℕ) (member : block ∈ small) (p : ℕ) (present : p ∈ block) : p.Prime :=
    allPrime p ((mem_powerset.mp (mem_filter.mp (mem_filter.mp member).1).1) present)
  have injective : Set.InjOn product (small : Set (Finset ℕ)) := by
    intro a aMember b bMember equal
    have aFactors : (product a).primeFactors = a := Nat.primeFactors_prod (primeFactor a aMember)
    have bFactors : (product b).primeFactors = b := Nat.primeFactors_prod (primeFactor b bMember)
    rw [← aFactors, ← bFactors, equal]
  have imageSubset : small.image product ⊆ Icc 1 ⌊sqrt cutoff⌋₊ := by
    intro n present
    obtain ⟨block, member, rfl⟩ := mem_image.mp present
    apply mem_Icc.mpr
    exact ⟨Nat.one_le_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr (fun p hp => (primeFactor block member p hp).ne_zero)),
      (Nat.le_floor_iff (sqrt_nonneg _)).mpr (by rw [show ((product block : ℕ) : ℝ) = _ from Nat.cast_prod (fun p : ℕ => p) block]; exact (mem_filter.mp member).2)⟩
  have count := card_le_card imageSubset
  rw [card_image_of_injOn injective, Nat.card_Icc] at count
  simp only [add_tsub_cancel_right] at count
  exact (Nat.cast_le.mpr count).trans (Nat.floor_le (sqrt_nonneg _))

/-- The real-root split counts the full accepted odd population, including
each distinct small product precisely once. -/
theorem centralOdd_products_count (primes : Finset ℕ)
    {cutoff constant : ℝ} {minPairs : ℕ} (height : 4 < log cutoff)
    (positive : 0 < cutoff) (allPrime : ∀ p ∈ primes, p.Prime)
    (theta : ∀ threshold : ℝ, 0 ≤ threshold →
      (∑ p ∈ primes.filter (fun p : ℕ => (p : ℝ) ≤ threshold), log (p : ℝ)) ≤ constant * threshold) :
    ((tailOddProducts primes cutoff minPairs).card : ℝ) ≤ sqrt cutoff +
      constant * cutoff * (∑ block ∈ tailEvenProducts primes minPairs, 1 / (∏ p ∈ block, (p : ℝ))) *
        (3 / (4 * log cutoff) + 1 / (4 * (log cutoff - 4))) := by
  let predicate (block : Finset ℕ) : Prop := (∏ p ∈ block, (p : ℝ)) ≤ sqrt cutoff
  let population := tailOddProducts primes cutoff minPairs
  have cards : population.card = (population.filter predicate).card +
      (population.filter fun block => ¬ predicate block).card := by
    exact (card_filter_add_card_filter_not (s := population) predicate).symm
  have added := add_le_add (centralOdd_small_product_count primes (cutoff := cutoff) (minPairs := minPairs) allPrime)
    (centralOdd_products_large_count primes (minPairs := minPairs) height positive allPrime theta)
  unfold population predicate at cards
  rw [cards, Nat.cast_add]
  simpa only [not_le] using added

/-- A physical marked product pays the exact exterior prime-window cap,
without the multiplicative prime-count constant used by the late tail. -/
theorem centralMarked_even_products_count [GeneralizedRiemannHypothesis] (primes exterior : Finset ℕ)
    {height cutoff : ℝ} {minPairs : ℕ} (heightLarge : 4500 ≤ height)
    (cutoffNonnegative : 0 ≤ cutoff) (primesPositive : ∀ p ∈ primes, 1 ≤ p)
    (allMarks : ∀ q ∈ exterior, q.Prime ∧ height < (q : ℝ)) :
    ((tailMarkedEvenProducts primes exterior cutoff minPairs).card : ℝ) ≤
      (cutoff / log height) * (∑ block ∈ tailEvenProducts primes minPairs,
        1 / (∏ p ∈ block, (p : ℝ))) := by
  have heightPositive : 0 < height := by linarith
  have logPositive : 0 < log height := log_pos (by linarith)
  unfold tailMarkedEvenProducts
  rw [card_sigma, Nat.cast_sum, mul_sum]
  apply sum_le_sum
  intro block member
  let choices := exterior.filter fun q : ℕ => (q : ℝ) * (∏ p ∈ block, (p : ℝ)) ≤ cutoff
  have blockSubset := mem_powerset.mp (mem_filter.mp member).1
  have productPositive : 0 < ∏ p ∈ block, (p : ℝ) :=
    prod_pos (fun p inBlock => Nat.cast_pos.mpr (primesPositive p (blockSubset inBlock)))
  let threshold := cutoff / (∏ p ∈ block, (p : ℝ))
  have thresholdNonneg : 0 ≤ threshold := div_nonneg cutoffNonnegative productPositive.le
  by_cases existsChoice : choices.Nonempty
  · obtain ⟨q, present⟩ := existsChoice
    have choiceUpper (p : ℕ) (chosen : p ∈ choices) : (p : ℝ) ≤ threshold :=
      (le_div_iff₀ productPositive).mpr (mem_filter.mp chosen).2
    have ordered := (allMarks q (mem_filter.mp present).1).2.le.trans (choiceUpper q present)
    have included : choices ⊆ (Ioc ⌊height⌋₊ ⌊threshold⌋₊).filter Nat.Prime := by
      intro p chosen
      have data := allMarks p (mem_filter.mp chosen).1
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(Nat.floor_lt heightPositive.le).mpr data.2,
        (Nat.le_floor_iff thresholdNonneg).mpr (choiceUpper p chosen)⟩, data.1⟩
    have count := (Nat.cast_le.mpr (card_le_card included) : (choices.card : ℝ) ≤ _)
    exact count.trans ((centralOrdinary_primeWindow_count_le heightLarge ordered).trans_eq (by unfold threshold; ring))
  · have empty : choices = ∅ := not_nonempty_iff_eq_empty.mp existsChoice
    change (choices.card : ℝ) ≤ _
    rw [empty, card_empty, Nat.cast_zero]
    positivity

#print axioms centralOdd_products_count
#print axioms centralMarked_even_products_count

end
end UnifiedSievePilot

