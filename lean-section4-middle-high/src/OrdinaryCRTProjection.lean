import OrdinaryCRTAlgebra
import OrdinarySquare

namespace UnifiedSievePilot

open ChenSections Finset
open ChenSections.LowerSwitchedProofCharacters ChenSections.LowerSwitchedProofConductors ChenSections.LowerSwitchedProofProjection
open ChenSections.LowerSwitchedProofDeletion ChenSections.PrimitiveCharacters ChenSections.SquarefreeCharacters
open scoped Classical

noncomputable section

private def ordinaryCRTResidue (number input prime : ℕ) : ℂ := if prime ∣ number - input then 1 else 0

private def ordinaryCRTLocalFactor (number input prime : ℕ) : ℂ := ((prime : ℂ) - 1) * ordinaryCRTResidue number input prime - 1

private theorem ordinaryCRTBranch {prime number input : ℕ} (order : input ≤ number) :
    ((prime : ℤ) ∣ (input : ℤ) - (number : ℤ)) ↔ prime ∣ number - input := by
  rw [← dvd_neg, neg_sub, ← Int.natCast_sub order]
  exact_mod_cast Iff.rfl

private theorem ordinaryCRT_primitiveProduct {number input : ℕ} (order : input ≤ number) (selected : Finset ℕ)
    (prime : ∀ p ∈ selected, p.Prime) (numberUnit : number.Coprime (modulus selected))
    (inputUnit : input.Coprime (modulus selected)) :
    ((modulus selected).totient : ℂ) * primitiveInner (modulus selected) number input =
      ∏ p ∈ selected, ordinaryCRTLocalFactor number input p := by
  have squarefree := squarefree_modulus selected prime
  have factors : (modulus selected).primeFactors = selected := Nat.primeFactors_prod prime
  rw [totient_modulus selected prime, squarefreePrimitiveProjector squarefree _ _
    (Nat.isCoprime_iff_coprime.mpr numberUnit) (Nat.isCoprime_iff_coprime.mpr inputUnit), factors,
    ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p member
  have large : (1 : ℝ) < p := by exact_mod_cast (prime p member).one_lt
  have nonzero : (p : ℂ) - 1 ≠ 0 := by
    intro zero
    have realPart := congrArg Complex.re zero
    simp at realPart
    linarith only [large, realPart]
  simp only [ordinaryCRTLocalFactor, ordinaryCRTResidue, ordinaryCRTBranch order]
  field_simp [nonzero]

private theorem ordinaryCRT_coprime_subproduct {number : ℕ} {selected eligible : Finset ℕ}
    (subset : selected ⊆ eligible) (unit : number.Coprime (modulus eligible)) : number.Coprime (modulus selected) :=
  Nat.coprime_prod_right_iff.mpr (fun p member => Nat.coprime_prod_right_iff.mp unit p (subset member))

theorem ordinaryCRT_modulusProjection {number input : ℕ} (order : input ≤ number) (selected : Finset ℕ)
    (prime : ∀ p ∈ selected, p.Prime) (numberUnit : number.Coprime (modulus selected))
    (inputUnit : input.Coprime (modulus selected)) :
    ((modulus selected).totient : ℂ) * (if modulus selected ∣ number - input then (1 : ℂ) else 0) =
      ∑ conductor ∈ selected.powerset, ((modulus conductor).totient : ℂ) * primitiveInner (modulus conductor) number input := by
  have expanded := Finset.sum_congr (s₁ := selected.powerset) (s₂ := selected.powerset) rfl (fun conductor member =>
    ordinaryCRT_primitiveProduct order conductor (fun p inside => prime p (Finset.mem_powerset.mp member inside))
      (ordinaryCRT_coprime_subproduct (Finset.mem_powerset.mp member) numberUnit)
      (ordinaryCRT_coprime_subproduct (Finset.mem_powerset.mp member) inputUnit))
  rw [expanded, ← Finset.prod_one_add]
  by_cases hit : ∀ p ∈ selected, p ∣ number - input
  · rw [ite_eq_left ((modulus_dvd_iff selected prime _).mpr hit), mul_one, totient_modulus selected prime]
    apply Finset.prod_congr rfl
    intro p member
    simp [ordinaryCRTLocalFactor, ordinaryCRTResidue, hit p member]
  · rw [ite_eq_right (fun divides => hit ((modulus_dvd_iff selected prime _).mp divides)), mul_zero]
    push Not at hit
    obtain ⟨p, member, excluded⟩ := hit
    exact (Finset.prod_eq_zero member (by simp [ordinaryCRTLocalFactor, ordinaryCRTResidue, excluded])).symm

private theorem ordinaryCRTPrimitiveInner_character_sum (conductor : ℕ) (positive : 0 < conductor) (number input : ℕ) :
    (conductor.totient : ℂ) * primitiveInner conductor number input =
      ∑ χ ∈ primitiveFamily conductor,
        star (χ ((number : ℤ) : ZMod conductor)) * χ ((input : ℤ) : ZMod conductor) := by
  have nonzero : (conductor.totient : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr positive).ne'
  unfold primitiveInner
  field_simp [nonzero]

/-- A product of the actual local centered Selberg factors is a signed sum
over its true primitive characters, with the common phase at `number`. -/
theorem ordinaryCRTCenteredProduct_character_sum {number input : ℕ} (order : input ≤ number)
    (selected : Finset ℕ) (prime : ∀ p ∈ selected, p.Prime)
    (numberUnit : number.Coprime (modulus selected)) (inputUnit : input.Coprime (modulus selected)) :
    (∏ p ∈ selected, (ordinaryCentered p (p ∣ number - input) : ℂ)) =
      (-1 : ℂ) ^ selected.card * ∑ χ ∈ primitiveFamily (modulus selected),
        star (χ ((number : ℤ) : ZMod (modulus selected))) * χ ((input : ℤ) : ZMod (modulus selected)) := by
  have positive : 0 < modulus selected := Finset.prod_pos (fun p member => (prime p member).pos)
  calc
    _ = ∏ p ∈ selected, (-1 : ℂ) * ordinaryCRTLocalFactor number input p := by
      apply Finset.prod_congr rfl
      intro p _
      by_cases hit : p ∣ number - input <;>
        simp [ordinaryCentered, ordinaryCRTLocalFactor, ordinaryCRTResidue, hit] <;> ring
    _ = _ := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, ← ordinaryCRT_primitiveProduct order selected prime numberUnit inputUnit,
        ordinaryCRTPrimitiveInner_character_sum _ positive]

/-- The same matrix of divisibility columns groups by actual primitive
conductors. Each accepted divisor contributes to the common projector at
every conductor supported by that divisor. -/
theorem ordinaryCRTTable_projection {number input : ℕ} (order : input ≤ number)
    (eligible : Finset ℕ) (prime : ∀ p ∈ eligible, p.Prime)
    (numberUnit : number.Coprime (modulus eligible)) (inputUnit : input.Coprime (modulus eligible))
    (coeff : Finset ℕ → ℝ) :
    (∑ d ∈ eligible.powerset, (coeff d : ℂ) * ((modulus d).totient : ℂ) *
      (if modulus d ∣ number - input then (1 : ℂ) else 0)) =
      ∑ conductor ∈ eligible.powerset, (upperCoefficient coeff eligible conductor : ℂ) *
        (((modulus conductor).totient : ℂ) * primitiveInner (modulus conductor) number input) := by
  let kernel := fun conductor : Finset ℕ => ((modulus conductor).totient : ℂ) * primitiveInner (modulus conductor) number input
  have lifted (d : Finset ℕ) (selected : d ∈ eligible.powerset) :
      ((modulus d).totient : ℂ) * (if modulus d ∣ number - input then (1 : ℂ) else 0) =
        ∑ conductor ∈ eligible.powerset, if conductor ⊆ d then kernel conductor else 0 := by
    have subset := Finset.mem_powerset.mp selected
    rw [ordinaryCRT_modulusProjection order d (fun p member => prime p (subset member))
      (ordinaryCRT_coprime_subproduct subset numberUnit) (ordinaryCRT_coprime_subproduct subset inputUnit),
      ← Finset.sum_filter]
    have equation : eligible.powerset.filter (fun conductor => conductor ⊆ d) = d.powerset := by
      ext conductor
      simp only [Finset.mem_filter, Finset.mem_powerset]
      exact ⟨And.right, fun contained => ⟨contained.trans subset, contained⟩⟩
    rw [equation]
  calc
    _ = ∑ d ∈ eligible.powerset, ∑ conductor ∈ eligible.powerset,
        (coeff d : ℂ) * (if conductor ⊆ d then kernel conductor else 0) := by
      apply Finset.sum_congr rfl
      intro d selected
      rw [mul_assoc, lifted d selected, Finset.mul_sum]
    _ = ∑ conductor ∈ eligible.powerset, (upperCoefficient coeff eligible conductor : ℂ) * kernel conductor := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro conductor _
      unfold upperCoefficient
      rw [Complex.ofReal_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro d _
      by_cases contained : conductor ⊆ d <;> simp [contained]

/-- At each genuine primitive character all compatible divisors carry the
same phase. The coefficient is their grouped signed sum. -/
theorem ordinaryCRTTable_character_sum {number input : ℕ} (order : input ≤ number)
    (eligible : Finset ℕ) (prime : ∀ p ∈ eligible, p.Prime)
    (numberUnit : number.Coprime (modulus eligible)) (inputUnit : input.Coprime (modulus eligible))
    (coeff : Finset ℕ → ℝ) :
    (∑ d ∈ eligible.powerset, (coeff d : ℂ) * ((modulus d).totient : ℂ) *
      (if modulus d ∣ number - input then (1 : ℂ) else 0)) =
      ∑ conductor ∈ eligible.powerset, (upperCoefficient coeff eligible conductor : ℂ) *
        ∑ χ ∈ primitiveFamily (modulus conductor),
          star (χ ((number : ℤ) : ZMod (modulus conductor))) * χ ((input : ℤ) : ZMod (modulus conductor)) := by
  rw [ordinaryCRTTable_projection order eligible prime numberUnit inputUnit coeff]
  apply Finset.sum_congr rfl
  intro conductor member
  have modulusPositive : 0 < modulus conductor := Finset.prod_pos
    (fun p inside => (prime p (Finset.mem_powerset.mp member inside)).pos)
  rw [ordinaryCRTPrimitiveInner_character_sum _ modulusPositive]

#print axioms ordinaryCRT_modulusProjection
#print axioms ordinaryCRTTable_projection
#print axioms ordinaryCRTTable_character_sum
#print axioms ordinaryCRTCenteredProduct_character_sum

end

end UnifiedSievePilot
