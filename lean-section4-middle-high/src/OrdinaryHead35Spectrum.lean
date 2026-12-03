import OrdinaryCRTAlgebra

namespace UnifiedSievePilot

open Finset
open ChenSections.LowerSwitchedProofCharacters (modulus)
open ChenSections.LowerSwitchedProofDeletion (upperCoefficient)
open ChenSections.PrimitiveCharacters (primitiveFamily)
open scoped Classical

noncomputable section

def ordinaryHighSpectrumHead : Finset ℕ := {3, 5}

private theorem ordinaryHighSpectrumHead_volume :
    (∏ p ∈ ordinaryHighSpectrumHead, (1 - ordinaryPrimeDensity p)) = (3 / 8 : ℝ) := by
  norm_num [ordinaryHighSpectrumHead, ordinaryPrimeDensity, Finset.prod_insert]

/-- Each head conductor of the exact head 15 has the same primitive mass.
The two-prime high square is charged using four such head conductors. -/
theorem ordinaryHighHead35_mass {conductor : Finset ℕ} (included : conductor ⊆ ordinaryHighSpectrumHead) :
    |upperCoefficient (ordinaryCRTSignCoefficient (fun _ => True)) ordinaryHighSpectrumHead conductor| *
      ((primitiveFamily (modulus conductor)).card : ℝ) = 3 / 8 := by
  have admissible : ∀ p ∈ ordinaryHighSpectrumHead ∪ (∅ : Finset ℕ), p.Prime ∧ 3 ≤ p := by
    intro p member
    simp [ordinaryHighSpectrumHead] at member
    rcases member with rfl | rfl <;> decide
  have actual := ordinaryCRTExactHead_primitiveMass ordinaryHighSpectrumHead ∅ conductor ∅ (by simp)
    included (by simp) admissible ({∅} : Finset (Finset ℕ)) (by simp) (fun _ => True)
    (by intro h inHead t inTail; simp at inTail; subst t; simp)
  rw [show conductor ∪ (∅ : Finset ℕ) = conductor by simp] at actual
  simpa [ordinaryHighSpectrumHead_volume, ordinaryConductorPolynomial] using actual

theorem ordinaryHighHead35_moments :
    ordinaryCRTFourierMoment ordinaryHighSpectrumHead (ordinaryCRTSignCoefficient (fun _ => True)) (fun _ => 1) =
        (3 / 2 : ℝ) ∧
    ordinaryCRTFourierMoment ordinaryHighSpectrumHead (ordinaryCRTSignCoefficient (fun _ => True))
        (fun m => Real.log (m : ℝ)) = (3 / 2 : ℝ) * (Real.log 15 / 2) := by
  have four : ordinaryHighSpectrumHead.powerset = ({∅, {3}, {5}, {3, 5}} : Finset (Finset ℕ)) := by
    decide +kernel
  have weight (price : ℕ → ℝ) :
      ordinaryCRTFourierMoment ordinaryHighSpectrumHead (ordinaryCRTSignCoefficient (fun _ => True)) price =
      ∑ d ∈ ordinaryHighSpectrumHead.powerset, (3 / 8 : ℝ) * price (modulus d) := by
    unfold ordinaryCRTFourierMoment
    apply Finset.sum_congr rfl
    intro d member
    rw [ordinaryHighHead35_mass (Finset.mem_powerset.mp member)]
  constructor
  · rw [weight, four]
    simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    norm_num
  · rw [weight, four]
    simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
    norm_num [modulus, Finset.prod_insert]
    rw [show (15 : ℝ) = 3 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    ring

#print axioms ordinaryHighHead35_moments

end

end UnifiedSievePilot
