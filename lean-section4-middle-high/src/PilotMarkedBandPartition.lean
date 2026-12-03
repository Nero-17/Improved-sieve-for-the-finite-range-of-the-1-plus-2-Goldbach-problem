import PilotMarkedBandAggregate
import PilotMarkedPrincipalActual

namespace UnifiedSievePilot

open scoped BigOperators Classical

noncomputable section

/-- A mark between the first and last edges belongs to exactly one of the
half-open windows. Repeated edges are allowed. -/
theorem markedBand_unique {edge : ℕ → ℝ} (monotone : Monotone edge) {count : ℕ} {mark : ℝ}
    (left : edge 0 < mark) (right : mark ≤ edge count) :
    ∃! index : Fin count, edge index.val < mark ∧ mark ≤ edge (index.val + 1) := by
  let found : ∃ index : ℕ, mark ≤ edge index := ⟨count, right⟩
  let terminal := Nat.find found
  have terminalBound : terminal ≤ count := Nat.find_min' found right
  have terminalPositive : 0 < terminal := by
    by_contra! zero
    have picked := Nat.find_spec found
    change mark ≤ edge terminal at picked
    rw [show terminal = 0 by omega] at picked
    exact (not_le_of_gt left) picked
  let index : Fin count := ⟨terminal - 1, by omega⟩
  have insideLeft : edge index.val < mark := by
    apply lt_of_not_ge
    intro invalid
    have minimal : terminal ≤ index.val := Nat.find_min' found invalid
    have chosen : index.val = terminal - 1 := rfl
    omega
  have insideRight : mark ≤ edge (index.val + 1) := by
    have chosen : index.val + 1 = terminal := by dsimp [index]; omega
    rw [chosen]
    exact Nat.find_spec found
  refine ⟨index, ⟨insideLeft, insideRight⟩, ?_⟩
  intro other adjacent
  apply Fin.ext
  by_contra! distinct
  rcases lt_or_gt_of_ne distinct with lower | higher
  · exact (not_le_of_gt insideLeft) (adjacent.2.trans (monotone (by omega)))
  · exact (not_le_of_gt adjacent.1) (insideRight.trans (monotone (by omega)))

theorem markedBand_sum_partition {count : ℕ} (edge : ℕ → ℝ) (monotone : Monotone edge)
    (marks : Finset ℕ) (weight : ℕ → ℝ)
    (support : ∀ p ∈ marks, edge 0 < (p : ℝ) ∧ (p : ℝ) ≤ edge count) :
    (∑ p ∈ marks, weight p) =
      ∑ index : Fin count, ∑ p ∈ marks.filter
        (fun p : ℕ => edge index.val < (p : ℝ) ∧ (p : ℝ) ≤ edge (index.val + 1)), weight p := by
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro prime member
  obtain ⟨index, inside, unique⟩ := markedBand_unique monotone (support prime member).1 (support prime member).2
  symm
  rw [Finset.sum_eq_single index]
  · simp [inside]
  · intro other included different
    exact ite_eq_right (fun accepted => different (unique other accepted))
  · simp

def markedBandPhysicalEdge (left right : ℝ) (count : ℕ) (index : ℕ) : ℝ :=
  Real.exp ((3 / 32 : ℝ) * left +
    ((21 / 80 : ℝ) * right - (3 / 32 : ℝ) * left) * index / count)

theorem markedBandPhysicalEdge_monotone {left right : ℝ} (positive : 0 ≤ left) (ordered : left ≤ right)
    (count : ℕ) : Monotone (markedBandPhysicalEdge left right count) := by
  intro first second increasing
  unfold markedBandPhysicalEdge
  apply Real.exp_le_exp.mpr
  have slope : 0 ≤ (21 / 80 : ℝ) * right - (3 / 32 : ℝ) * left := by linarith
  have casted : (first : ℝ) ≤ (second : ℝ) := by exact_mod_cast increasing
  exact add_le_add le_rfl (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left casted slope) (Nat.cast_nonneg count))

theorem markedBandPhysicalEdge_first_last {left right : ℝ} {count : ℕ} (positive : 0 < count) :
    markedBandPhysicalEdge left right count 0 = Real.exp ((3 / 32 : ℝ) * left) ∧
    markedBandPhysicalEdge left right count count = Real.exp ((21 / 80 : ℝ) * right) := by
  unfold markedBandPhysicalEdge
  constructor
  · simp
  · rw [mul_div_cancel_right₀ _ (Nat.cast_pos.mpr positive).ne']
    congr 1
    ring

#print axioms markedBand_sum_partition
#print axioms markedBandPhysicalEdge_first_last

end

end UnifiedSievePilot
