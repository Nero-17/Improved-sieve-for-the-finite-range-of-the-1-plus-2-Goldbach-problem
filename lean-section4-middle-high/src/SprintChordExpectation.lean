import SprintChordVirtual
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace UnifiedSievePilot

open Finset
open scoped BigOperators Classical

noncomputable section

private theorem sprintChord_sum_masks (coordinates : Finset ℕ) (onHit onMiss : ℕ → ℝ) :
    (∑ mask ∈ coordinates.powerset, ∏ p ∈ coordinates, if p ∈ mask then onHit p else onMiss p) =
      ∏ p ∈ coordinates, (onHit p + onMiss p) := by
  rw [Finset.prod_add]
  apply Finset.sum_congr rfl
  intro mask hm
  let value (p : ℕ) := if p ∈ mask then onHit p else onMiss p
  have part := (Finset.prod_sdiff (f := value) (Finset.mem_powerset.mp hm)).symm
  have onHits : (∏ p ∈ mask, value p) = ∏ p ∈ mask, onHit p := by
    exact Finset.prod_congr rfl (fun p hp => if_pos hp)
  have onMisses : (∏ p ∈ coordinates \ mask, value p) = ∏ p ∈ coordinates \ mask, onMiss p := by
    exact Finset.prod_congr rfl (fun p hp => if_neg (Finset.mem_sdiff.mp hp).2)
  rw [onHits, onMisses, mul_comm] at part
  exact part

private theorem sprintChord_expected_centered {prime : ℕ} {degree : ℕ}
    (aboveTwo : 2 < prime) (degreeBound : degree ≤ 2) :
    (1 / ((prime : ℝ) - 1)) * ordinaryCentered prime True ^ degree +
        (((prime : ℝ) - 2) / ((prime : ℝ) - 1)) * ordinaryCentered prime False ^ degree =
      if degree = 0 then 1 else if degree = 1 then 0 else (prime : ℝ) - 2 := by
  have large : (2 : ℝ) < prime := by exact_mod_cast aboveTwo
  have denominator : (prime : ℝ) - 1 ≠ 0 := by linarith only [large]
  interval_cases degree <;> simp [ordinaryCentered] <;> field_simp [denominator] <;> ring

/-- Independence evaluates every virtual coordinate of a squarefree product
pair exactly. Single occurrences vanish and double occurrences give p−2. -/
theorem sprintChord_maskedProduct_expectation (coordinates omitted : Finset ℕ)
    (omittedIncluded : omitted ⊆ coordinates) (degree : ℕ → ℕ)
    (degreeBound : ∀ p ∈ omitted, degree p ≤ 2) (aboveTwo : ∀ p ∈ omitted, 2 < p)
    (hit : ℕ → Prop) (avoids : ∀ p ∈ omitted, ¬ hit p) :
    (∑ mask ∈ omitted.powerset,
      (∏ p ∈ omitted, if p ∈ mask then 1 / ((p : ℝ) - 1) else ((p : ℝ) - 2) / ((p : ℝ) - 1)) *
      (∏ p ∈ coordinates, ordinaryCentered p (hit p ∨ p ∈ mask) ^ degree p)) =
      (∏ p ∈ coordinates \ omitted, ordinaryCentered p (hit p) ^ degree p) *
        (∏ p ∈ omitted, (if degree p = 0 then 1 else if degree p = 1 then 0 else (p : ℝ) - 2)) := by
  let onHit (p : ℕ) := (1 / ((p : ℝ) - 1)) * ordinaryCentered p True ^ degree p
  let onMiss (p : ℕ) := (((p : ℝ) - 2) / ((p : ℝ) - 1)) * ordinaryCentered p False ^ degree p
  let active := ∏ p ∈ coordinates \ omitted, ordinaryCentered p (hit p) ^ degree p
  have splitCoordinates (mask : Finset ℕ) (inside : mask ⊆ omitted) :
      (∏ p ∈ coordinates, ordinaryCentered p (hit p ∨ p ∈ mask) ^ degree p) = active *
        ∏ p ∈ omitted, ordinaryCentered p (p ∈ mask) ^ degree p := by
    rw [← Finset.prod_sdiff (f := fun p => ordinaryCentered p (hit p ∨ p ∈ mask) ^ degree p) omittedIncluded]
    congr 1
    · unfold active
      apply Finset.prod_congr rfl
      intro p hp
      have notMask : p ∉ mask := fun hm => (Finset.mem_sdiff.mp hp).2 (inside hm)
      simp [notMask]
    · apply Finset.prod_congr rfl
      intro p hp
      simp [avoids p hp]
  calc
    _ = active * (∑ mask ∈ omitted.powerset, ∏ p ∈ omitted, if p ∈ mask then onHit p else onMiss p) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro mask hm
      rw [splitCoordinates mask (Finset.mem_powerset.mp hm)]
      rw [← mul_assoc, mul_comm _ active, mul_assoc, ← Finset.prod_mul_distrib]
      congr 1
      apply Finset.prod_congr rfl
      intro p _
      by_cases member : p ∈ mask <;> simp [member, onHit, onMiss]
    _ = _ := by
      rw [sprintChord_sum_masks]
      congr 1
      apply Finset.prod_congr rfl
      intro p hp
      exact sprintChord_expected_centered (aboveTwo p hp) (degreeBound p hp)

#print axioms sprintChord_maskedProduct_expectation

end

end UnifiedSievePilot
