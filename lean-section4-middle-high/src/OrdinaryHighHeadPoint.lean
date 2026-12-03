import OrdinaryCRTProjection
import OrdinaryVirtualSquareSpectrum

namespace UnifiedSievePilot

open Finset
open ChenSections.LowerSwitchedProofCharacters (modulus)
open ChenSections.PrimitiveCharacters (primitiveFamily)
open scoped Classical

noncomputable section

def ordinaryHighHeadExpansionCoefficient (head conductor : Finset ℕ) : ℝ :=
  (∏ p ∈ head, (1 - ordinaryPrimeDensity p)) * ∏ p ∈ conductor, (1 / ((p : ℝ) - 2))

/-- Pointwise CRT expansion of the true surviving 3/5 head multiplied by
any of the constant, singleton or two-prime centered square terms. -/
theorem ordinaryHighHeadCentered_character_sum {number input : ℕ} (order : input ≤ number)
    (head selected : Finset ℕ) (separate : Disjoint head selected)
    (prime : ∀ p ∈ head ∪ selected, p.Prime)
    (large : ∀ p ∈ head, 3 ≤ p)
    (numberUnit : number.Coprime (modulus (head ∪ selected)))
    (inputUnit : input.Coprime (modulus (head ∪ selected))) :
    (if ∀ p ∈ head, ¬ p ∣ number - input then (1 : ℂ) else 0) *
      (∏ p ∈ selected, (ordinaryCentered p (p ∣ number - input) : ℂ)) =
      ∑ conductor ∈ head.powerset,
        (ordinaryHighHeadExpansionCoefficient head conductor : ℂ) * (-1 : ℂ) ^ (conductor ∪ selected).card *
          ∑ χ ∈ primitiveFamily (modulus (conductor ∪ selected)),
            star (χ ((number : ℤ) : ZMod (modulus (conductor ∪ selected)))) *
              χ ((input : ℤ) : ZMod (modulus (conductor ∪ selected))) := by
  let centered := fun p : ℕ => (ordinaryCentered p (p ∣ number - input) : ℂ)
  let density := fun p : ℕ => ((1 - ordinaryPrimeDensity p : ℝ) : ℂ)
  have localFactor (p : ℕ) (member : p ∈ head) :
      (if p ∣ number - input then (0 : ℂ) else 1) = density p * (1 + (1 / ((p : ℝ) - 2) : ℝ) * centered p) := by
    have atLeast : (3 : ℝ) ≤ p := by exact_mod_cast large p member
    have one : (p : ℝ) - 1 ≠ 0 := by linarith only [atLeast]
    have two : (p : ℝ) - 2 ≠ 0 := by linarith only [atLeast]
    have realEquality : (if p ∣ number - input then (0 : ℝ) else 1) =
        (1 - ordinaryPrimeDensity p) * (1 + (1 / ((p : ℝ) - 2)) * ordinaryCentered p (p ∣ number - input)) := by
      by_cases hit : p ∣ number - input <;>
        simp [ordinaryCentered, ordinaryPrimeDensity, hit] <;>
        field_simp [one, two] <;> ring <;> simp
    have cast := congrArg (fun value : ℝ => (value : ℂ)) realEquality
    by_cases hit : p ∣ number - input <;> simpa [centered, density, hit] using cast
  have indicator : (if ∀ p ∈ head, ¬ p ∣ number - input then (1 : ℂ) else 0) =
      ∏ p ∈ head, (if p ∣ number - input then (0 : ℂ) else 1) := by
    by_cases survives : ∀ p ∈ head, ¬ p ∣ number - input
    · rw [if_pos survives]
      exact (Finset.prod_eq_one fun p member => if_neg (survives p member)).symm
    · rw [if_neg survives]
      push Not at survives
      obtain ⟨p, member, hit⟩ := survives
      exact (Finset.prod_eq_zero (f := fun p => if p ∣ number - input then (0 : ℂ) else 1) member (if_pos hit)).symm
  rw [indicator, Finset.prod_congr rfl localFactor, Finset.prod_mul_distrib, Finset.prod_one_add, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro conductor member
  have subset := Finset.mem_powerset.mp member
  have unionSub : conductor ∪ selected ⊆ head ∪ selected := Finset.union_subset_union subset (by rfl)
  have selectedPrime : ∀ p ∈ conductor ∪ selected, p.Prime := fun p member => prime p (unionSub member)
  have selectedUnit {n : ℕ} (unit : n.Coprime (modulus (head ∪ selected))) :
      n.Coprime (modulus (conductor ∪ selected)) :=
    Nat.coprime_prod_right_iff.mpr (fun p member => Nat.coprime_prod_right_iff.mp unit p (unionSub member))
  rw [Finset.prod_mul_distrib]
  have expansion := ordinaryCRTCenteredProduct_character_sum order (conductor ∪ selected)
    selectedPrime (selectedUnit numberUnit) (selectedUnit inputUnit)
  change (∏ p ∈ head, density p) * ((∏ p ∈ conductor, ((1 / ((p : ℝ) - 2) : ℝ) : ℂ)) *
    (∏ p ∈ conductor, centered p)) * (∏ p ∈ selected, centered p) = _
  calc
    _ = ((∏ p ∈ head, density p) * ∏ p ∈ conductor, ((1 / ((p : ℝ) - 2) : ℝ) : ℂ)) *
      ((∏ p ∈ conductor, centered p) * ∏ p ∈ selected, centered p) := by ring
    _ = _ := by
      rw [← Finset.prod_union (separate.mono_left subset), expansion, ordinaryHighHeadExpansionCoefficient,
        Complex.ofReal_mul, Complex.ofReal_prod, Complex.ofReal_prod]
      simp only [density, mul_assoc]

#print axioms ordinaryHighHeadCentered_character_sum

end

end UnifiedSievePilot
