import SprintCentralOrdinaryPrimeCount
import SprintCentralOrdinaryTripleSquare
import SprintTailDistributionSubsetMass

namespace UnifiedSievePilot

open Finset Real ChenSections
open scoped BigOperators

noncomputable section

def centralOrdinaryPrimeEnvelope (value : ℝ) : ℝ := (1 + 1.5 / value) / value

private theorem centralOrdinary_primeEnvelope_nonneg {value : ℝ} (positive : 0 < value) :
    0 ≤ centralOrdinaryPrimeEnvelope value := by unfold centralOrdinaryPrimeEnvelope; positivity

private theorem centralOrdinary_primeEnvelope_antitone {left right : ℝ} (positive : 0 < left)
    (ordered : left ≤ right) : centralOrdinaryPrimeEnvelope right ≤ centralOrdinaryPrimeEnvelope left := by
  have rightPositive := positive.trans_le ordered
  have reciprocals : (1 : ℝ) / right ≤ 1 / left :=
    div_le_div_of_nonneg_left (by norm_num) positive ordered
  have corrected : (1 : ℝ) + 1.5 / right ≤ 1 + 1.5 / left :=
    add_le_add le_rfl (div_le_div_of_nonneg_left (by norm_num) positive ordered)
  unfold centralOrdinaryPrimeEnvelope
  rw [div_eq_mul_one_div (1 + 1.5 / right) right, div_eq_mul_one_div (1 + 1.5 / left) left]
  exact mul_le_mul corrected reciprocals (by positivity) (by positivity)

private theorem centralOrdinary_orderedPairs_card (primes : Finset ℕ) :
    (((primes.sigma fun larger => primes.filter (· < larger)).card : ℕ) : ℝ) ≤ (primes.card : ℝ)^2 / 2 := by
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
    have firstIn : larger ∈ ({otherLarge, otherSmall} : Finset ℕ) := by
      change ({larger, smaller} : Finset ℕ) = {otherLarge, otherSmall} at equal
      rw [← equal]
      simp
    have secondIn : otherLarge ∈ ({larger, smaller} : Finset ℕ) := by
      rw [show ({larger, smaller} : Finset ℕ) = {otherLarge, otherSmall} from equal]
      simp
    simp only [mem_insert, mem_singleton] at firstIn secondIn
    have sameLarge : larger = otherLarge := by omega
    subst otherLarge
    have smallIn : smaller ∈ ({larger, otherSmall} : Finset ℕ) := by
      rw [← show ({larger, smaller} : Finset ℕ) = {larger, otherSmall} from equal]
      simp
    simp only [mem_insert, mem_singleton] at smallIn
    have sameSmall : smaller = otherSmall := by omega
    subst otherSmall
    rfl
  have count := card_le_card inside
  rw [card_image_of_injOn injective] at count
  have factorial := tail_subset_rank_mass_le primes (fun _ => 1) (fun _ _ => zero_le_one) 2
  simp only [prod_const_one, sum_const, nsmul_eq_mul, mul_one] at factorial
  norm_num [Nat.factorial] at factorial
  exact (Nat.cast_le.mpr count).trans (by simpa only [card_powersetCard] using factorial)

/-- The larger-prime split of the exact marked triple retains the
first Rosser gate above the split and the exterior cutoff below it. -/
theorem centralOrdinary_sharpTriple_numerator [GeneralizedRiemannHypothesis]
    (primes : Finset ℕ) {split ceiling charge : ℝ}
    (splitLarge : 2000 ≤ split) (ordered : split ≤ ceiling) (ceilingLog : log ceiling ≤ 27)
    (allPrime : ∀ p ∈ primes, p.Prime) (physical : ∀ p ∈ primes, (p : ℝ) ≤ ceiling) :
    (∑ larger ∈ primes, ∑ smaller ∈ primes.filter (· < larger),
      min (exp charge / split^3) (exp charge / (larger : ℝ)^3)) ≤
      1.64 * (exp charge / split) * centralOrdinaryPrimeEnvelope (log split)^2 := by
  classical
  let below := primes.filter (fun p : ℕ => (p : ℝ) ≤ split)
  let above := primes.filter (fun p : ℕ => ¬(p : ℝ) ≤ split)
  let envelope := centralOrdinaryPrimeEnvelope (log split)
  have splitPositive : 0 < split := by linarith
  have logPositive : 0 < log split := log_pos (by linarith)
  have envelopeNonnegative : 0 ≤ envelope := centralOrdinary_primeEnvelope_nonneg logPositive
  have belowSubset : below ⊆ (Icc 0 ⌊split⌋₊).filter Nat.Prime := by
    intro p present
    obtain ⟨member, bounded⟩ := mem_filter.mp present
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _, Nat.le_floor bounded⟩, allPrime p member⟩
  have countBelow : (below.card : ℝ) ≤ split * envelope := by
    refine (Nat.cast_le.mpr (card_le_card belowSubset)).trans ((centralOrdinary_primeCount_from2000 splitLarge).trans_eq ?_)
    dsimp only [envelope, centralOrdinaryPrimeEnvelope]
    ring
  have productsBelow :
      (∑ larger ∈ below, ∑ smaller ∈ primes.filter (· < larger),
        min (exp charge / split^3) (exp charge / (larger : ℝ)^3)) ≤
        (exp charge / split) * envelope^2 / 2 := by
    have replace (larger : ℕ) (member : larger ∈ below) :
        primes.filter (· < larger) = below.filter (· < larger) := by
      ext smaller
      simp only [below, mem_filter]
      constructor
      · rintro ⟨inPrimes, before⟩
        exact ⟨⟨inPrimes, (Nat.cast_le.mpr before.le).trans (mem_filter.mp member).2⟩, before⟩
      · rintro ⟨⟨inPrimes, _⟩, before⟩
        exact ⟨inPrimes, before⟩
    have counts := centralOrdinary_orderedPairs_card below
    rw [card_sigma, Nat.cast_sum] at counts
    have squares : (below.card : ℝ)^2 ≤ (split * envelope)^2 := by
      exact pow_le_pow_left₀ (Nat.cast_nonneg below.card) countBelow 2
    calc
      _ ≤ ∑ larger ∈ below, ∑ smaller ∈ below.filter (· < larger), exp charge / split^3 := by
        apply sum_le_sum
        intro larger member
        rw [replace larger member]
        exact sum_le_sum (fun _ _ => min_le_left _ _)
      _ = (∑ larger ∈ below, ((below.filter (· < larger)).card : ℝ)) * (exp charge / split^3) := by
        simp only [sum_const, nsmul_eq_mul, sum_mul]
      _ ≤ ((split * envelope)^2 / 2) * (exp charge / split^3) :=
        mul_le_mul_of_nonneg_right (counts.trans (div_le_div_of_nonneg_right squares (by norm_num))) (by positivity)
      _ = _ := by field_simp [splitPositive.ne'] <;> ring
  have allSquare :
      (∑ s ∈ above, (1 : ℝ) / (s : ℝ)^2) ≤ 1.14 / (split * log split) :=
    centralOrdinary_triple_reciprocalSquare splitLarge ordered ceilingLog above
      (fun s hp => allPrime s (mem_filter.mp hp).1)
      (fun s hp => ⟨lt_of_not_ge (mem_filter.mp hp).2, physical s (mem_filter.mp hp).1⟩)
  have productsAbove :
      (∑ larger ∈ above, ∑ smaller ∈ primes.filter (· < larger),
        min (exp charge / split^3) (exp charge / (larger : ℝ)^3)) ≤
        1.14 * (exp charge / split) * envelope ^ 2 := by
    calc
      _ ≤ ∑ larger ∈ above, (exp charge * envelope) * (1 / (larger : ℝ)^2) := by
        apply sum_le_sum
        intro larger member
        have largerLarge := splitLarge.trans_lt (lt_of_not_ge (mem_filter.mp member).2)
        have largerPositive : (0 : ℝ) < larger := by linarith only [largerLarge]
        have logOrder := log_le_log splitPositive (lt_of_not_ge (mem_filter.mp member).2).le
        let choices := primes.filter (· < larger)
        have included : choices ⊆ (Icc 0 larger).filter Nat.Prime := by
          intro smaller present
          exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _, (mem_filter.mp present).2.le⟩,
            allPrime smaller (mem_filter.mp present).1⟩
        have choicesBound : (choices.card : ℝ) ≤ (larger : ℝ) * envelope := by
          have primeCount := centralOrdinary_primeCount_from2000 largerLarge.le
          rw [Nat.floor_natCast] at primeCount
          refine (Nat.cast_le.mpr (card_le_card included)).trans (primeCount.trans ?_)
          calc
            _ = (larger : ℝ) * centralOrdinaryPrimeEnvelope (log (larger : ℝ)) := by unfold centralOrdinaryPrimeEnvelope; ring
            _ ≤ _ := mul_le_mul_of_nonneg_left (centralOrdinary_primeEnvelope_antitone logPositive logOrder)
              largerPositive.le
        calc
          _ ≤ ∑ smaller ∈ choices, exp charge / (larger : ℝ)^3 :=
            sum_le_sum (fun _ _ => min_le_right _ _)
          _ = (choices.card : ℝ) * (exp charge / (larger : ℝ)^3) := by simp [nsmul_eq_mul]
          _ ≤ ((larger : ℝ) * envelope) * (exp charge / (larger : ℝ)^3) :=
            mul_le_mul_of_nonneg_right choicesBound (by positivity)
          _ = _ := by field_simp [largerPositive.ne'] <;> ring
      _ = (exp charge * envelope) * (∑ larger ∈ above, 1 / (larger : ℝ)^2) := by rw [mul_sum]
      _ ≤ (exp charge * envelope) * (1.14 / (split * log split)) :=
        mul_le_mul_of_nonneg_left allSquare (by positivity)
      _ = 1.14 * (exp charge / split) * envelope * (1 / log split) := by ring
      _ ≤ _ := by
        rw [pow_two, ← mul_assoc]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        unfold envelope centralOrdinaryPrimeEnvelope
        exact (div_le_div_of_nonneg_right (by linarith only [show 0 ≤ 1.5 / log split by positivity])
          logPositive.le)
  rw [← sum_filter_add_sum_filter_not primes (fun p : ℕ => (p : ℝ) ≤ split)]
  change _ + _ ≤ _
  linarith only [productsBelow, productsAbove]

#print axioms centralOrdinary_sharpTriple_numerator

end
end UnifiedSievePilot
