import SprintChordSquare
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace UnifiedSievePilot

open Finset
open scoped BigOperators Classical

noncomputable section

/-- A product pair from the marked Selberg square has a multilinear expansion.
The empty term survives only when the two squarefree prime sets are equal. -/
theorem sprintChord_centeredPair_expansion (left right : Finset ℕ) (hit : ℕ → Prop) :
    (∏ p ∈ left, ordinaryCentered p (hit p)) * (∏ p ∈ right, ordinaryCentered p (hit p)) =
      ∑ chosen ∈ (left ∩ right).powerset,
        ((∏ p ∈ chosen, -((p : ℝ) - 3)) * (∏ p ∈ (left ∩ right) \ chosen, ((p : ℝ) - 2))) *
          ∏ p ∈ ((left \ right) ∪ (right \ left)) ∪ chosen, ordinaryCentered p (hit p) := by
  let centered (p : ℕ) := ordinaryCentered p (hit p)
  let difference := (left \ right) ∪ (right \ left)
  have leftEq : left \ (left ∩ right) = left \ right := by
    ext p
    simp only [Finset.mem_sdiff, Finset.mem_inter]
    tauto
  have rightEq : right \ (left ∩ right) = right \ left := by
    ext p
    simp only [Finset.mem_sdiff, Finset.mem_inter]
    tauto
  have leftProduct : (∏ p ∈ left, centered p) =
      (∏ p ∈ left \ right, centered p) * ∏ p ∈ left ∩ right, centered p := by
    rw [← leftEq, Finset.prod_sdiff Finset.inter_subset_left]
  have rightProduct : (∏ p ∈ right, centered p) =
      (∏ p ∈ right \ left, centered p) * ∏ p ∈ left ∩ right, centered p := by
    rw [← rightEq, Finset.prod_sdiff Finset.inter_subset_right]
  have differenceDisjoint : Disjoint (left \ right) (right \ left) := by
    apply Finset.disjoint_left.mpr
    intro p lp rp
    exact (Finset.mem_sdiff.mp lp).2 (Finset.mem_sdiff.mp rp).1
  have chosenDisjoint (chosen : Finset ℕ) (inside : chosen ⊆ left ∩ right) : Disjoint difference chosen := by
    apply Finset.disjoint_left.mpr
    intro p dp cp
    have overlap := Finset.mem_inter.mp (inside cp)
    rcases Finset.mem_union.mp dp with leftOnly | rightOnly
    · exact (Finset.mem_sdiff.mp leftOnly).2 overlap.2
    · exact (Finset.mem_sdiff.mp rightOnly).2 overlap.1
  have prodSquares : ((∏ p ∈ left ∩ right, centered p) * ∏ p ∈ left ∩ right, centered p) =
      ∏ p ∈ left ∩ right, centered p ^ 2 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun p _ => (pow_two (centered p)).symm)
  have overlapExpansion : (∏ p ∈ left ∩ right, centered p ^ 2) =
      ∑ chosen ∈ (left ∩ right).powerset,
        (∏ p ∈ chosen, -((p : ℝ) - 3) * centered p) *
          ∏ p ∈ (left ∩ right) \ chosen, ((p : ℝ) - 2) := by
    calc
      _ = ∏ p ∈ left ∩ right, (-((p : ℝ) - 3) * centered p + ((p : ℝ) - 2)) := by
        apply Finset.prod_congr rfl
        intro p _
        rw [show centered p ^ 2 = ((p : ℝ) - 2) - ((p : ℝ) - 3) * centered p from
          ordinaryCentered_sq p (hit p)]
        ring
      _ = _ := Finset.prod_add _ _ _
  change (∏ p ∈ left, centered p) * (∏ p ∈ right, centered p) = _
  calc
    _ = (∏ p ∈ difference, centered p) * (∏ p ∈ left ∩ right, centered p ^ 2) := by
      rw [leftProduct, rightProduct, show difference = (left \ right) ∪ (right \ left) from rfl,
        Finset.prod_union differenceDisjoint, ← prodSquares]
      ring
    _ = _ := by
      rw [overlapExpansion, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro chosen inside
      rw [Finset.prod_mul_distrib]
      change _ = _ * ∏ p ∈ difference ∪ chosen, centered p
      rw [Finset.prod_union (chosenDisjoint chosen (Finset.mem_powerset.mp inside))]
      ring

#print axioms sprintChord_centeredPair_expansion

end

end UnifiedSievePilot
