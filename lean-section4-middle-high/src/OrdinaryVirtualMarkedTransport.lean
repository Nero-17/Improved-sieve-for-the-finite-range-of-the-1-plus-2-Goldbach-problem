import OrdinaryVirtualMarkedError
import OrdinaryVirtualRosserWeights

namespace UnifiedSievePilot

open Finset
open ChenSections.LowerSwitchedProofCharacters (modulus)
open ChenSections.LowerSwitchedProofDeletion (upperCoefficient)
open ChenSections.PrimitiveCharacters (primitiveFamily)
open scoped BigOperators Classical

noncomputable section

def ordinaryPilotMarkedInputs (number mark : ℕ) : Finset ℕ :=
  ((Finset.range number).filter
    (fun input => input.Coprime number ∧ ∀ prime ∈ ordinaryPilotPruningBases, ¬prime ∣ input)).filter
    (fun input => mark ∣ number - input)

def ordinaryVirtualProjectedPoint (eligible active : Finset ℕ) (coeff : Finset ℕ → ℝ)
    (complement : ℕ) : ℝ :=
  ∑ divisor ∈ eligible.powerset, coeff divisor *
    (((modulus (divisor ∩ active)).totient : ℝ) *
      if modulus (divisor ∩ active) ∣ complement then (1 : ℝ) else 0)

/-- The marked Λ column is exactly the sum of the virtual full divisor
weights on the actual pruned, marked input set. -/
theorem ordinaryVirtualMarkedColumn_eq_sum (number mark : ℕ) (eligible active : Finset ℕ)
    (prime : ∀ p ∈ active, p.Prime) (pruned : active ⊆ ordinaryPilotPruningBases)
    (numberUnit : number.Coprime (modulus active)) (coeff : Finset ℕ → ℝ) :
    ordinaryVirtualMarkedProjectedColumn number mark eligible active coeff =
      ((∑ input ∈ ordinaryPilotMarkedInputs number mark,
        ordinaryMangoldtWeight number input *
          ordinaryVirtualProjectedPoint eligible active coeff (number - input)) : ℝ) := by
  let inputs := ordinaryPilotMarkedInputs number mark
  let χValue := fun conductor (χ : DirichletCharacter ℂ (modulus conductor)) (input : ℕ) =>
    star (χ (number : ZMod (modulus conductor))) * χ (input : ZMod (modulus conductor))
  have inputUnit (input : ℕ) (member : input ∈ inputs) : input.Coprime (modulus active) := by
    apply Nat.coprime_prod_right_iff.mpr
    intro p support
    exact (((prime p support).coprime_iff_not_dvd).mpr
      ((mem_filter.mp (mem_filter.mp member).1).2.2 p (pruned support))).symm
  have inputOrder (input : ℕ) (member : input ∈ inputs) : input ≤ number :=
    (mem_range.mp (mem_filter.mp (mem_filter.mp member).1).1).le
  have projected (input : ℕ) (member : input ∈ inputs) :
      (ordinaryVirtualProjectedPoint eligible active coeff (number - input) : ℂ) =
        ∑ conductor ∈ active.powerset, (upperCoefficient coeff eligible conductor : ℂ) *
          ∑ χ ∈ primitiveFamily (modulus conductor), χValue conductor χ input := by
    unfold ordinaryVirtualProjectedPoint
    simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast,
      apply_ite Complex.ofReal, Complex.ofReal_one, Complex.ofReal_zero]
    simpa only [χValue, Int.cast_natCast] using ordinaryVirtualCRTTable_character_sum
      (inputOrder input member) eligible active prime numberUnit (inputUnit input member) coeff
  have reindex (conductor : Finset ℕ) :
      (∑ χ ∈ primitiveFamily (modulus conductor),
        ordinaryMarkedPrunedCharacterColumn number mark (modulus conductor) χ) =
      ∑ input ∈ inputs, ∑ χ ∈ primitiveFamily (modulus conductor),
        (ordinaryMangoldtWeight number input : ℂ) * χValue conductor χ input := by
    change (∑ χ ∈ primitiveFamily (modulus conductor), ∑ input ∈ inputs,
      (ordinaryMangoldtWeight number input : ℂ) * χValue conductor χ input) = _
    exact Finset.sum_comm
  unfold ordinaryVirtualMarkedProjectedColumn
  simp_rw [reindex, Finset.mul_sum]
  rw [Finset.sum_comm (s := active.powerset) (t := inputs)]
  simp only [Complex.ofReal_sum, Complex.ofReal_mul]
  apply Finset.sum_congr rfl
  intro input member
  rw [projected input member]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro conductor _
  apply Finset.sum_congr rfl
  intro χ _
  ring

#print axioms ordinaryVirtualMarkedColumn_eq_sum

end
end UnifiedSievePilot
