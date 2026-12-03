import SprintChordExpansion

namespace UnifiedSievePilot

open Finset
open scoped BigOperators Classical

noncomputable section

/-- The absolute character-mass factors in the multilinear expansion of
one Selberg product. Each shared coordinate contributes (p−2)². -/
theorem sprintChord_centeredPair_mass (left right : Finset ℕ) :
    (∑ chosen ∈ (left ∩ right).powerset,
      ((∏ p ∈ chosen, ((p : ℝ) - 3)) * (∏ p ∈ (left ∩ right) \ chosen, ((p : ℝ) - 2))) *
        ∏ p ∈ ((left \ right) ∪ (right \ left)) ∪ chosen, ((p : ℝ) - 2)) =
      (∏ p ∈ left, ((p : ℝ) - 2)) * ∏ p ∈ right, ((p : ℝ) - 2) := by
  let factor (p : ℕ) : ℝ := (p : ℝ) - 2
  let difference := (left \ right) ∪ (right \ left)
  have leftDiff : left \ (left ∩ right) = left \ right := by
    ext p
    simp only [Finset.mem_sdiff, Finset.mem_inter]
    tauto
  have rightDiff : right \ (left ∩ right) = right \ left := by
    ext p
    simp only [Finset.mem_sdiff, Finset.mem_inter]
    tauto
  have leftProduct : (∏ p ∈ left, factor p) =
      (∏ p ∈ left \ right, factor p) * ∏ p ∈ left ∩ right, factor p := by
    rw [← leftDiff, Finset.prod_sdiff Finset.inter_subset_left]
  have rightProduct : (∏ p ∈ right, factor p) =
      (∏ p ∈ right \ left, factor p) * ∏ p ∈ left ∩ right, factor p := by
    rw [← rightDiff, Finset.prod_sdiff Finset.inter_subset_right]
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
  calc
    _ = (∏ p ∈ difference, factor p) *
        ∑ chosen ∈ (left ∩ right).powerset,
          (∏ p ∈ chosen, ((p : ℝ) - 3) * factor p) * ∏ p ∈ (left ∩ right) \ chosen, factor p := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro chosen inside
      change _ * (∏ p ∈ difference ∪ chosen, factor p) = _
      rw [Finset.prod_union (chosenDisjoint chosen (Finset.mem_powerset.mp inside)), Finset.prod_mul_distrib]
      ring
    _ = (∏ p ∈ difference, factor p) * ∏ p ∈ left ∩ right, (factor p * factor p) := by
      rw [← Finset.prod_add]
      congr 1
      apply Finset.prod_congr rfl
      intro p _
      unfold factor
      ring
    _ = _ := by
      change (∏ p ∈ (left \ right) ∪ (right \ left), factor p) *
        (∏ p ∈ left ∩ right, (factor p * factor p)) =
        (∏ p ∈ left, factor p) * ∏ p ∈ right, factor p
      rw [Finset.prod_union differenceDisjoint, Finset.prod_mul_distrib, leftProduct, rightProduct]
      ring

/-- Each character selected by the pair expansion has conductor logarithm
at most the sum of the two squarefree index logarithms. -/
theorem sprintChord_centeredPair_log_bound {left right selected : Finset ℕ}
    (supported : selected ⊆ left ∪ right) :
    (∑ p ∈ selected, Real.log (p : ℝ)) ≤
      (∑ p ∈ left, Real.log (p : ℝ)) + ∑ p ∈ right, Real.log (p : ℝ) := by
  apply (Finset.sum_le_sum_of_subset_of_nonneg supported (fun p _ _ => Real.log_natCast_nonneg p)).trans
  have intersection : 0 ≤ ∑ p ∈ left ∩ right, Real.log (p : ℝ) :=
    Finset.sum_nonneg fun p _ => Real.log_natCast_nonneg p
  have split := Finset.sum_union_inter (s₁ := left) (s₂ := right) (f := fun p : ℕ => Real.log (p : ℝ))
  linarith only [split, intersection]

#print axioms sprintChord_centeredPair_mass
#print axioms sprintChord_centeredPair_log_bound

end

end UnifiedSievePilot
