import SprintChordExpectation
import SprintChordExpansion

namespace UnifiedSievePilot

open Finset
open scoped BigOperators Classical

noncomputable section

/-- Virtual averaging preserves an active multilinear term and kills any
term with a missing coordinate. -/
theorem sprintChord_centeredMask_expectation (selected omitted : Finset ℕ)
    (aboveTwo : ∀ p ∈ omitted, 2 < p) (hit : ℕ → Prop) (avoids : ∀ p ∈ omitted, ¬ hit p) :
    (∑ mask ∈ omitted.powerset,
      (∏ p ∈ omitted, if p ∈ mask then 1 / ((p : ℝ) - 1) else ((p : ℝ) - 2) / ((p : ℝ) - 1)) *
      ∏ p ∈ selected, ordinaryCentered p (hit p ∨ p ∈ mask)) =
      if Disjoint selected omitted then ∏ p ∈ selected, ordinaryCentered p (hit p) else 0 := by
  let degree (p : ℕ) : ℕ := if p ∈ selected then 1 else 0
  have degreeSmall (p : ℕ) (_ : p ∈ omitted) : degree p ≤ 2 := by
    simp only [degree]
    split <;> decide
  have expectation := sprintChord_maskedProduct_expectation (selected ∪ omitted) omitted
    Finset.subset_union_right degree degreeSmall aboveTwo hit avoids
  have maskProduct (mask : Finset ℕ) :
      (∏ p ∈ selected ∪ omitted, ordinaryCentered p (hit p ∨ p ∈ mask) ^ degree p) =
        ∏ p ∈ selected, ordinaryCentered p (hit p ∨ p ∈ mask) := by
    calc
      _ = ∏ p ∈ selected, ordinaryCentered p (hit p ∨ p ∈ mask) ^ degree p := by
        symm
        apply Finset.prod_subset Finset.subset_union_left
        intro p _ outside
        simp [degree, outside]
      _ = _ := Finset.prod_congr rfl (fun p hp => by simp [degree, hp])
  simp_rw [maskProduct] at expectation
  rw [expectation]
  split
  · rename_i separated
    have active : (selected ∪ omitted) \ omitted = selected := by
      ext p
      simp only [Finset.mem_sdiff, Finset.mem_union]
      exact ⟨fun h => h.1.resolve_right h.2, fun hp =>
        ⟨Or.inl hp, Finset.disjoint_left.mp separated hp⟩⟩
    rw [active]
    have activeValue : (∏ p ∈ selected, ordinaryCentered p (hit p) ^ degree p) =
        ∏ p ∈ selected, ordinaryCentered p (hit p) :=
      Finset.prod_congr rfl (fun p hp => by simp [degree, hp])
    have missingValue : (∏ p ∈ omitted, if degree p = 0 then (1 : ℝ)
        else if degree p = 1 then 0 else (p : ℝ) - 2) = 1 := by
      apply Finset.prod_eq_one
      intro p hp
      have outside : p ∉ selected := Finset.disjoint_left.mp separated.symm hp
      simp [degree, outside]
    rw [activeValue, missingValue, mul_one]
  · rename_i overlapping
    rw [Finset.disjoint_left] at overlapping
    push Not at overlapping
    obtain ⟨p, selectedPrime, omittedPrime⟩ := overlapping
    have missingValue : (∏ p ∈ omitted, if degree p = 0 then (1 : ℝ)
        else if degree p = 1 then 0 else (p : ℝ) - 2) = 0 :=
      Finset.prod_eq_zero omittedPrime (by simp [degree, selectedPrime])
    rw [missingValue, mul_zero]

/-- The exact virtual product-pair expansion keeps only active
coordinates. The surviving empty term retains the full diagonal. -/
theorem sprintChord_virtualPair_expansion (left right omitted : Finset ℕ)
    (aboveTwo : ∀ p ∈ omitted, 2 < p) (hit : ℕ → Prop) (avoids : ∀ p ∈ omitted, ¬ hit p) :
    (∑ mask ∈ omitted.powerset,
      (∏ p ∈ omitted, if p ∈ mask then 1 / ((p : ℝ) - 1) else ((p : ℝ) - 2) / ((p : ℝ) - 1)) *
      ((∏ p ∈ left, ordinaryCentered p (hit p ∨ p ∈ mask)) *
        ∏ p ∈ right, ordinaryCentered p (hit p ∨ p ∈ mask))) =
      ∑ chosen ∈ (left ∩ right).powerset,
        let selected := ((left \ right) ∪ (right \ left)) ∪ chosen
        ((∏ p ∈ chosen, -((p : ℝ) - 3)) * (∏ p ∈ (left ∩ right) \ chosen, ((p : ℝ) - 2))) *
          (if Disjoint selected omitted then ∏ p ∈ selected, ordinaryCentered p (hit p) else 0) := by
  simp_rw [sprintChord_centeredPair_expansion left right, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro chosen _
  rw [← sprintChord_centeredMask_expectation _ _ aboveTwo hit avoids, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro mask _
  ring

#print axioms sprintChord_centeredMask_expectation
#print axioms sprintChord_virtualPair_expansion

end

end UnifiedSievePilot
