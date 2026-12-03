import OrdinaryHighHeadPoint

namespace UnifiedSievePilot

open Finset
open ChenSections.LowerSwitchedProofCharacters (modulus)
open ChenSections.PrimitiveCharacters (primitiveFamily)
open scoped Classical

noncomputable section

/-- Exact exchange of the physical sum and the primitive-family sum. The input
set can include any previously checked progression and Mangoldt pruning. -/
theorem ordinaryHighCenteredColumns_eq {number : ℕ} (inputs : Finset ℕ) (weight : ℕ → ℂ)
    (head selected : Finset ℕ) (separate : Disjoint head selected)
    (prime : ∀ p ∈ head ∪ selected, p.Prime) (large : ∀ p ∈ head, 3 ≤ p)
    (numberUnit : number.Coprime (modulus (head ∪ selected)))
    (validInput : ∀ n ∈ inputs, n ≤ number ∧ n.Coprime (modulus (head ∪ selected))) :
    (∑ n ∈ inputs, weight n * ((if ∀ p ∈ head, ¬ p ∣ number - n then (1 : ℂ) else 0) *
      (∏ p ∈ selected, (ordinaryCentered p (p ∣ number - n) : ℂ)))) =
      ∑ conductor ∈ head.powerset,
        (ordinaryHighHeadExpansionCoefficient head conductor : ℂ) * (-1 : ℂ) ^ (conductor ∪ selected).card *
          ∑ χ ∈ primitiveFamily (modulus (conductor ∪ selected)),
            ∑ n ∈ inputs, weight n * (star (χ ((number : ℤ) : ZMod (modulus (conductor ∪ selected)))) *
              χ ((n : ℤ) : ZMod (modulus (conductor ∪ selected)))) := by
  calc
    _ = ∑ n ∈ inputs, weight n *
        (∑ conductor ∈ head.powerset, (ordinaryHighHeadExpansionCoefficient head conductor : ℂ) *
          (-1 : ℂ) ^ (conductor ∪ selected).card * ∑ χ ∈ primitiveFamily (modulus (conductor ∪ selected)),
            star (χ ((number : ℤ) : ZMod (modulus (conductor ∪ selected)))) *
              χ ((n : ℤ) : ZMod (modulus (conductor ∪ selected)))) := by
      apply Finset.sum_congr rfl
      intro n member
      rw [ordinaryHighHeadCentered_character_sum (validInput n member).1 head selected separate prime large
        numberUnit (validInput n member).2]
    _ = _ := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro conductor _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro χ _
      apply Finset.sum_congr rfl
      intro n _
      ring

#print axioms ordinaryHighCenteredColumns_eq

end

end UnifiedSievePilot
