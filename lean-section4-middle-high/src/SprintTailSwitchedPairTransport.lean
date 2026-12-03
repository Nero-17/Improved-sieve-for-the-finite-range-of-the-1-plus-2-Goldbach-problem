import SprintTailSwitchedPhysicalStrip
import SprintTailSwitchedMissingMass

namespace UnifiedSievePilot

open Finset
open scoped Classical

noncomputable section

def sprintTailSwitchedRetainedPairs (N radius : ℕ) : Finset (Finset ℕ × Finset ℕ) :=
  let indices := switchedDivisorIndices (switchedEligiblePrimes radius) radius
  let missing := switchedMissingPrimes N radius
  (indices ×ˢ indices).filter (fun pair => pair.1 ∩ missing = pair.2 ∩ missing)

/-- Every surviving pair embeds in the product of a removed support and
two missing-free indices. Extending a positive envelope pays exactly the
inverse of one joint virtual survival factor. -/
theorem sprintTailSwitched_pairEnvelope_transport {ι : Type*} [DecidableEq ι]
    (N radius : ℕ) (target : Finset ι) (toIndex : Finset ℕ × Finset ℕ → ι)
    (unique : ∀ left right : Finset ℕ × Finset ℕ,
      left.1 ∪ left.2 ⊆ switchedEligiblePrimes radius →
      right.1 ∪ right.2 ⊆ switchedEligiblePrimes radius →
      toIndex left = toIndex right → left = right)
    (included : ∀ pair ∈ sprintTailSwitchedRetainedPairs N radius,
      toIndex (pair.1 \ switchedMissingPrimes N radius, pair.2 \ switchedMissingPrimes N radius) ∈ target)
    (cost : ι → ℝ) (positive : ∀ index ∈ target, 0 ≤ cost index) :
    let missing := switchedMissingPrimes N radius
    (∑ pair ∈ sprintTailSwitchedRetainedPairs N radius,
      switchedDivisorWeight (pair.1 ∩ missing) * cost (toIndex (pair.1 \ missing, pair.2 \ missing))) ≤
      (switchedVirtualSurvivalProduct missing.toList)⁻¹ * ∑ index ∈ target, cost index := by
  intro missing
  let pairs := sprintTailSwitchedRetainedPairs N radius
  let stripped (pair : Finset ℕ × Finset ℕ) := (pair.1 \ missing, pair.2 \ missing)
  let mapping (pair : Finset ℕ × Finset ℕ) := (pair.1 ∩ missing, toIndex (stripped pair))
  have eligible (pair : Finset ℕ × Finset ℕ) (member : pair ∈ pairs) :
      (stripped pair).1 ∪ (stripped pair).2 ⊆ switchedEligiblePrimes radius := by
    obtain ⟨left, right⟩ := mem_product.mp (mem_filter.mp member).1
    intro p inUnion
    exact (mem_union.mp inUnion).elim
      (fun h => (mem_powerset.mp (mem_filter.mp left).1) (mem_sdiff.mp h).1)
      (fun h => (mem_powerset.mp (mem_filter.mp right).1) (mem_sdiff.mp h).1)
  have restores (pair : Finset ℕ × Finset ℕ) (member : pair ∈ pairs) :
      (stripped pair).1 ∪ (mapping pair).1 = pair.1 ∧ (stripped pair).2 ∪ (mapping pair).1 = pair.2 := by
    have common := (mem_filter.mp member).2
    have partition (factors : Finset ℕ) : (factors \ missing) ∪ (factors ∩ missing) = factors := by
      ext p
      by_cases inMissing : p ∈ missing <;> simp [inMissing]
    change (pair.1 \ missing) ∪ (pair.1 ∩ missing) = pair.1 ∧
      (pair.2 \ missing) ∪ (pair.1 ∩ missing) = pair.2
    exact ⟨partition _, common.symm ▸ partition _⟩
  have injective : Set.InjOn mapping (↑pairs : Set (Finset ℕ × Finset ℕ)) := by
    intro before beforeIn after afterIn equal
    have removedEq := congrArg Prod.fst equal
    have strippedEq := unique (stripped before) (stripped after) (eligible _ beforeIn) (eligible _ afterIn)
      (congrArg Prod.snd equal)
    apply Prod.ext
    · rw [← (restores before beforeIn).1, ← (restores after afterIn).1, strippedEq, removedEq]
    · rw [← (restores before beforeIn).2, ← (restores after afterIn).2, strippedEq, removedEq]
  have subset : pairs.image mapping ⊆ missing.powerset ×ˢ target := by
    intro product member
    obtain ⟨pair, covered, rfl⟩ := mem_image.mp member
    exact mem_product.mpr ⟨mem_powerset.mpr inter_subset_right, included pair covered⟩
  let charge (pair : Finset ℕ × ι) := switchedDivisorWeight pair.1 * cost pair.2
  have nonnegative (pair : Finset ℕ × ι) (member : pair ∈ missing.powerset ×ˢ target) :
      0 ≤ charge pair := by
    obtain ⟨inMissing, inTarget⟩ := mem_product.mp member
    apply mul_nonneg _ (positive _ inTarget)
    unfold switchedDivisorWeight
    apply prod_nonneg
    intro p inSupport
    have eligible := (mem_filter.mp ((mem_powerset.mp inMissing) inSupport)).1
    have above : (2 : ℝ) < p := by exact_mod_cast (show 2 < p from
      (by decide : 2 < 11).trans_le (switchedEligiblePrimes_spec eligible).1)
    exact div_nonneg zero_le_one (sub_nonneg.mpr above.le)
  change (∑ pair ∈ pairs, charge (mapping pair)) ≤ _
  rw [← sum_image injective]
  calc
    _ ≤ ∑ pair ∈ missing.powerset ×ˢ target, charge pair :=
      sum_le_sum_of_subset_of_nonneg subset (fun pair member _ => nonnegative pair member)
    _ = _ := by
      rw [sum_product]
      simp only [charge, ← mul_sum, ← sum_mul]
      rw [sprintTailSwitched_missingMass_powerset_eq N radius]

#print axioms sprintTailSwitched_pairEnvelope_transport

end

end UnifiedSievePilot
