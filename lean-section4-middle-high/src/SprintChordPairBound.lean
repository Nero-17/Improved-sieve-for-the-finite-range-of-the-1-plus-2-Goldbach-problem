import SprintChordPairPrice

namespace UnifiedSievePilot

open Finset
open scoped BigOperators Classical

noncomputable section

private theorem sprintChord_abs_product (coordinates : Finset ℕ) (value : ℕ → ℝ) :
    |∏ p ∈ coordinates, value p| = ∏ p ∈ coordinates, |value p| := by
  induction coordinates using Finset.induction_on with
  | empty => simp
  | @insert p coordinates fresh ih => rw [Finset.prod_insert fresh, Finset.prod_insert fresh, abs_mul, ih]

private theorem sprintChord_pairCoordinates_eq_empty {left right chosen : Finset ℕ} :
    ((left \ right) ∪ (right \ left)) ∪ chosen = ∅ ↔ left = right ∧ chosen = ∅ := by
  constructor
  · intro empty
    have selectedEmpty (p : ℕ) (hp : p ∈ ((left \ right) ∪ (right \ left)) ∪ chosen) : False := by
      rw [empty] at hp
      exact Finset.notMem_empty _ hp
    refine ⟨?_, Finset.eq_empty_of_forall_notMem (fun p hp => selectedEmpty p (mem_union_right _ hp))⟩
    ext p
    classical
    constructor
    · intro hp
      by_contra rightAbsent
      exact selectedEmpty p (mem_union_left _ (mem_union_left _ (mem_sdiff.mpr ⟨hp, rightAbsent⟩)))
    · intro hp
      by_contra leftAbsent
      exact selectedEmpty p (mem_union_left _ (mem_union_right _ (mem_sdiff.mpr ⟨hp, leftAbsent⟩)))
  · rintro ⟨rfl, rfl⟩
    simp

/-- Pricing all signed terms from an actual squarefree pair keeps the full
diagonal and charges at most its product mass times the complete log rate. -/
theorem sprintChord_projectedPair_le (left right omitted : Finset ℕ) (term : Finset ℕ → ℝ)
    (principal scale base : ℝ) (scaleNonnegative : 0 ≤ scale) (baseNonnegative : 0 ≤ base)
    (large : ∀ p ∈ left ∪ right, 3 ≤ p)
    (termError : ∀ selected ⊆ left ∪ right, Disjoint selected omitted →
      |term selected - (if selected = ∅ then principal else 0)| ≤
        scale * (∏ p ∈ selected, ((p : ℝ) - 2)) * (base + ∑ p ∈ selected, Real.log (p : ℝ))) :
    (∑ chosen ∈ (left ∩ right).powerset,
      let selected := ((left \ right) ∪ (right \ left)) ∪ chosen
      ((∏ p ∈ chosen, -((p : ℝ) - 3)) * (∏ p ∈ (left ∩ right) \ chosen, ((p : ℝ) - 2))) *
        (if Disjoint selected omitted then term selected else 0)) ≤
      (if left = right then (∏ p ∈ left, ((p : ℝ) - 2)) * principal else 0) +
        scale * ((∏ p ∈ left, ((p : ℝ) - 2)) * ∏ p ∈ right, ((p : ℝ) - 2)) *
          (base + ((∑ p ∈ left, Real.log (p : ℝ)) + ∑ p ∈ right, Real.log (p : ℝ))) := by
  let coordinates (chosen : Finset ℕ) := ((left \ right) ∪ (right \ left)) ∪ chosen
  let coefficient (chosen : Finset ℕ) :=
    (∏ p ∈ chosen, -((p : ℝ) - 3)) * ∏ p ∈ (left ∩ right) \ chosen, ((p : ℝ) - 2)
  let productMass (chosen : Finset ℕ) := (∏ p ∈ chosen, ((p : ℝ) - 3)) *
    (∏ p ∈ (left ∩ right) \ chosen, ((p : ℝ) - 2)) * ∏ p ∈ coordinates chosen, ((p : ℝ) - 2)
  let completeLog := (∑ p ∈ left, Real.log (p : ℝ)) + ∑ p ∈ right, Real.log (p : ℝ)
  have support (chosen : Finset ℕ) (inside : chosen ⊆ left ∩ right) : coordinates chosen ⊆ left ∪ right := by
    intro p hp
    rcases mem_union.mp hp with difference | selected
    · rcases mem_union.mp difference with inLeft | inRight
      · exact mem_union_left _ (mem_sdiff.mp inLeft).1
      · exact mem_union_right _ (mem_sdiff.mp inRight).1
    · exact mem_union_left _ (mem_inter.mp (inside selected)).1
  have coefficientAbs (chosen : Finset ℕ) (inside : chosen ⊆ left ∩ right) :
      |coefficient chosen| = (∏ p ∈ chosen, ((p : ℝ) - 3)) *
         ∏ p ∈ (left ∩ right) \ chosen, ((p : ℝ) - 2) := by
    unfold coefficient
    rw [abs_mul, sprintChord_abs_product, sprintChord_abs_product]
    congr 1
    · apply Finset.prod_congr rfl
      intro p hp
      have atLeastThree : (3 : ℝ) ≤ p := by
        exact_mod_cast large p (mem_union_left _ (mem_inter.mp (inside hp)).1)
      rw [abs_neg, abs_of_nonneg (sub_nonneg.mpr atLeastThree)]
    · apply Finset.prod_congr rfl
      intro p hp
      have atLeastThree : (3 : ℝ) ≤ p := by
        exact_mod_cast large p (mem_union_left _ (mem_inter.mp (mem_sdiff.mp hp).1).1)
      exact abs_of_nonneg (by linarith)
  have totalLogNonnegative : 0 ≤ base + completeLog := by
    unfold completeLog
    exact add_nonneg baseNonnegative (add_nonneg
      (Finset.sum_nonneg fun p _ => Real.log_natCast_nonneg p)
      (Finset.sum_nonneg fun p _ => Real.log_natCast_nonneg p))
  have price (chosen : Finset ℕ) (eligible : chosen ∈ (left ∩ right).powerset) :
      coefficient chosen * (if Disjoint (coordinates chosen) omitted then term (coordinates chosen) else 0) ≤
       coefficient chosen * (if coordinates chosen = ∅ then principal else 0) +
         scale * productMass chosen * (base + completeLog) := by
    have within := support chosen (Finset.mem_powerset.mp eligible)
    have termMassNonnegative : 0 ≤ ∏ p ∈ coordinates chosen, ((p : ℝ) - 2) := by
      apply Finset.prod_nonneg
      intro p hp
      have atLeastThree : (3 : ℝ) ≤ p := by exact_mod_cast large p (within hp)
      linarith
    have massNonnegative : 0 ≤ productMass chosen := by
      unfold productMass
      rw [← coefficientAbs chosen (Finset.mem_powerset.mp eligible)]
      exact mul_nonneg (abs_nonneg _) termMassNonnegative
    by_cases active : Disjoint (coordinates chosen) omitted
    · rw [ite_eq_left active]
      have logBound := sprintChord_centeredPair_log_bound within
      have error := (termError (coordinates chosen) within active).trans
        (mul_le_mul_of_nonneg_left (add_le_add_right logBound base)
          (mul_nonneg scaleNonnegative termMassNonnegative))
      have signed : coefficient chosen *
          (term (coordinates chosen) - (if coordinates chosen = ∅ then principal else 0)) ≤
          scale * productMass chosen * (base + completeLog) := by
        calc
          _ ≤ |coefficient chosen * (term (coordinates chosen) -
            (if coordinates chosen = ∅ then principal else 0))| := le_abs_self _
          _ = |coefficient chosen| * |term (coordinates chosen) -
            (if coordinates chosen = ∅ then principal else 0)| := abs_mul ..
          _ ≤ |coefficient chosen| * ((scale * ∏ p ∈ coordinates chosen, ((p : ℝ) - 2)) *
              (base + completeLog)) := mul_le_mul_of_nonneg_left error (abs_nonneg _)
          _ = _ := by
            rw [coefficientAbs chosen (Finset.mem_powerset.mp eligible)]
            unfold productMass
            ring
      rw [mul_sub] at signed
      linarith only [signed]
    · have nonempty : coordinates chosen ≠ ∅ := fun empty => active (by simp [empty])
      simp only [ite_eq_right active, ite_eq_right nonempty, mul_zero, zero_add]
      exact mul_nonneg (mul_nonneg scaleNonnegative massNonnegative) totalLogNonnegative
  refine (Finset.sum_le_sum price).trans_eq ?_
  rw [Finset.sum_add_distrib]
  congr 1
  · by_cases same : left = right
    · subst right
      simp only [ite_true, Finset.inter_self]
      rw [Finset.sum_eq_single (∅ : Finset ℕ)]
      · simp [coordinates, coefficient]
      · intro chosen _ nonempty
        simp [coordinates, nonempty]
      · simp
    · rw [ite_eq_right same]
      apply Finset.sum_eq_zero
      intro chosen _
      rw [ite_eq_right (fun empty => same (sprintChord_pairCoordinates_eq_empty.mp empty).1), mul_zero]
  · simp_rw [mul_assoc]
    rw [← Finset.mul_sum, ← Finset.sum_mul]
    have mass := sprintChord_centeredPair_mass left right
    change (∑ chosen ∈ (left ∩ right).powerset, productMass chosen) = _ at mass
    rw [mass]
    unfold completeLog
    ring

#print axioms sprintChord_projectedPair_le

end

end UnifiedSievePilot
