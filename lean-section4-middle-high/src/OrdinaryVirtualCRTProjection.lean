import OrdinaryCRTProjection

namespace UnifiedSievePilot

open Finset
open ChenSections.LowerSwitchedProofCharacters (modulus)
open ChenSections.LowerSwitchedProofDeletion (upperCoefficient)
open ChenSections.PrimitiveCharacters (primitiveFamily)
open scoped BigOperators Classical

noncomputable section

def ordinaryRestrictCRT {α : Type*} [AddCommMonoid α] (eligible active : Finset ℕ)
    (coeff : Finset ℕ → α) (selected : Finset ℕ) : α :=
  ∑ divisor ∈ eligible.powerset, if divisor ∩ active = selected then coeff divisor else 0

/-- Average out missing coordinates before evaluation. Summing divisors
by their active intersection preserves each remaining test function. -/
theorem ordinaryRestrictCRT_sum {α : Type*} [Semiring α] (eligible active : Finset ℕ)
    (coeff test : Finset ℕ → α) :
    (∑ selected ∈ active.powerset, ordinaryRestrictCRT eligible active coeff selected * test selected) =
      ∑ divisor ∈ eligible.powerset, coeff divisor * test (divisor ∩ active) := by
  unfold ordinaryRestrictCRT
  simp_rw [Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro divisor _
  symm
  rw [Finset.sum_eq_single (divisor ∩ active)]
  · simp
  · intro selected _ distinct
    exact ite_eq_right (Ne.symm distinct)
  · intro absent
    exact (absent (Finset.mem_powerset.mpr Finset.inter_subset_right)).elim

theorem ordinaryRestrictCRT_grouped (eligible active : Finset ℕ)
    (coeff : Finset ℕ → ℝ) {conductor : Finset ℕ} (supported : conductor ⊆ active) :
    upperCoefficient (ordinaryRestrictCRT eligible active coeff) active conductor =
      upperCoefficient coeff eligible conductor := by
  let test := fun chosen : Finset ℕ => if conductor ⊆ chosen then (1 : ℝ) else 0
  have indexed := ordinaryRestrictCRT_sum eligible active coeff test
  unfold upperCoefficient
  have intersection (divisor : Finset ℕ) : conductor ⊆ divisor ∩ active ↔ conductor ⊆ divisor :=
    ⟨fun subset => subset.trans Finset.inter_subset_left,
      fun subset p member => Finset.mem_inter.mpr ⟨subset member, supported member⟩⟩
  simpa only [test, mul_ite, mul_one, mul_zero, intersection] using indexed

/-- The virtual full coefficient has its original grouped coefficient at
each genuine active conductor. The missing coordinates contribute only
to the totient-normalized intersection of each original divisor. -/
theorem ordinaryVirtualCRTTable_character_sum {number input : ℕ} (order : input ≤ number)
    (eligible active : Finset ℕ) (prime : ∀ p ∈ active, p.Prime)
    (numberUnit : number.Coprime (modulus active)) (inputUnit : input.Coprime (modulus active))
    (coeff : Finset ℕ → ℝ) :
    (∑ divisor ∈ eligible.powerset, (coeff divisor : ℂ) *
        (((modulus (divisor ∩ active)).totient : ℂ) *
          (if modulus (divisor ∩ active) ∣ number - input then (1 : ℂ) else 0))) =
      ∑ conductor ∈ active.powerset, (upperCoefficient coeff eligible conductor : ℂ) *
        ∑ χ ∈ primitiveFamily (modulus conductor),
          star (χ ((number : ℤ) : ZMod (modulus conductor))) * χ ((input : ℤ) : ZMod (modulus conductor)) := by
  let test := fun selected : Finset ℕ => ((modulus selected).totient : ℂ) *
    (if modulus selected ∣ number - input then (1 : ℂ) else 0)
  have restriction := ordinaryRestrictCRT_sum eligible active (fun d => (coeff d : ℂ)) test
  have castRestrict (selected : Finset ℕ) :
      ordinaryRestrictCRT eligible active (fun d => (coeff d : ℂ)) selected =
        (ordinaryRestrictCRT (α := ℝ) eligible active coeff selected : ℂ) := by
    unfold ordinaryRestrictCRT
    rw [Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro divisor _
    by_cases same : divisor ∩ active = selected <;> simp [same]
  rw [← restriction]
  simp_rw [castRestrict]
  dsimp only [test]
  simp_rw [← mul_assoc]
  rw [ordinaryCRTTable_character_sum order active prime numberUnit inputUnit]
  apply Finset.sum_congr rfl
  intro conductor member
  rw [ordinaryRestrictCRT_grouped eligible active coeff (Finset.mem_powerset.mp member)]

#print axioms ordinaryRestrictCRT_grouped
#print axioms ordinaryVirtualCRTTable_character_sum

end

end UnifiedSievePilot
