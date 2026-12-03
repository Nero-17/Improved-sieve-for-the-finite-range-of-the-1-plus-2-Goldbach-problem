import SprintTailTerminalBlockPrice
import Batteries.Tactic.OpenPrivate

namespace UnifiedSievePilot

open Finset Real ChenSections
open scoped Classical BigOperators
open private terminal_density_pos terminal_weight_cancel from SprintTailTerminalBlockPrice

noncomputable section

/-- Keep the optional child's conductor increment and isolate the principal
pole in the empty primitive support. -/
theorem centralEarly_terminalLinear_norm_le (fixed children : Finset ℕ)
    (separate : Disjoint fixed children) (large : ∀ p ∈ fixed ∪ children, 3 ≤ p)
    (column : Finset ℕ → ℂ) (bodyPrice pole : ℝ) (fee : ℕ → ℝ)
    (poleNonnegative : 0 ≤ pole)
    (each : ∀ selected ⊆ fixed,
      ‖column selected‖ ≤ (bodyPrice + (if selected = ∅ then pole else 0)) *
        ∏ p ∈ selected, ((p : ℝ) - 2))
    (eachChild : ∀ selected ⊆ fixed, ∀ q ∈ children,
      ‖column (insert q selected)‖ ≤ (bodyPrice + fee q) *
        ∏ p ∈ insert q selected, ((p : ℝ) - 2)) :
    ‖sprintTailTerminalLinear fixed children column‖ ≤
      (bodyPrice + pole * ∏ p ∈ fixed, ordinaryPrimeDensity p) * sprintTailTerminalChildMass children +
      ∑ p ∈ children, (1 - ordinaryPrimeDensity p) * fee p := by
  let weight (selected : Finset ℕ) := ∏ p ∈ selected, ((p : ℝ) - 2)
  let constant := sprintTailTerminalChildConstant children
  let mass := sprintTailTerminalChildMass children
  let density := ∏ p ∈ fixed, ordinaryPrimeDensity p
  let moment := ∑ p ∈ children, (1 - ordinaryPrimeDensity p) * fee p
  have densityNN : 0 ≤ density := prod_nonneg fun p hp => (terminal_density_pos (large p (mem_union_left _ hp))).1
  have constLe : |constant| ≤ mass := le_add_of_nonneg_right
    (sum_nonneg fun p hp => (terminal_density_pos (large p (mem_union_right _ hp))).2)
  have row (selected : Finset ℕ) (member : selected ∈ fixed.powerset) :
      ‖(constant : ℂ) * column selected +
        ∑ p ∈ children, (ordinaryPrimeDensity p : ℂ) * column (insert p selected)‖ ≤
      (bodyPrice * mass + moment) * weight selected + if selected = ∅ then pole * |constant| else 0 := by
    have subset := mem_powerset.mp member
    have first : ‖(constant : ℂ) * column selected‖ ≤
        (bodyPrice + (if selected = ∅ then pole else 0)) * weight selected * |constant| := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left (each selected subset) (abs_nonneg constant)).trans_eq (by ring)
    have childrenBound : ‖∑ p ∈ children, (ordinaryPrimeDensity p : ℂ) * column (insert p selected)‖ ≤
        weight selected * ∑ p ∈ children, (1 - ordinaryPrimeDensity p) * (bodyPrice + fee p) := by
      refine (norm_sum_le _ _).trans ?_
      rw [mul_sum]
      apply sum_le_sum
      intro p hp
      have pLarge := large p (mem_union_right _ hp)
      have pReal : (3 : ℝ) ≤ p := by exact_mod_cast pLarge
      have pDensity := (terminal_density_pos pLarge).1
      have fresh : p ∉ selected := fun h => disjoint_left.mp separate (subset h) hp
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg pDensity]
      refine (mul_le_mul_of_nonneg_left (eachChild selected subset p hp) pDensity).trans_eq ?_
      rw [prod_insert fresh]
      unfold ordinaryPrimeDensity weight
      field_simp [show (p : ℝ) - 1 ≠ 0 by linarith only [pReal]] <;> ring
    have split : (∑ p ∈ children, (1 - ordinaryPrimeDensity p) * (bodyPrice + fee p)) =
        bodyPrice * (∑ p ∈ children, (1 - ordinaryPrimeDensity p)) + moment := by
      rw [mul_sum, ← sum_add_distrib]
      exact sum_congr rfl (fun _ _ => by ring)
    refine ((norm_add_le _ _).trans (add_le_add first childrenBound)).trans_eq ?_
    rw [split]
    unfold mass sprintTailTerminalChildMass
    by_cases empty : selected = ∅
    · simp only [empty, ite_true, weight, prod_empty, constant]
      ring
    · simp only [ite_eq_right empty, constant]
      ring
  have balance := terminal_weight_cancel fixed (fun p hp => large p (mem_union_left _ hp))
  change density * (∑ selected ∈ fixed.powerset, weight selected) = 1 at balance
  unfold sprintTailTerminalLinear
  rw [norm_mul, ← Complex.ofReal_prod, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg densityNN]
  have estimate : ‖∑ selected ∈ fixed.powerset, (-1 : ℂ)^selected.card *
      ((constant : ℂ) * column selected +
        ∑ p ∈ children, (ordinaryPrimeDensity p : ℂ) * column (insert p selected))‖ ≤
      ∑ selected ∈ fixed.powerset,
        ((bodyPrice * mass + moment) * weight selected + if selected = ∅ then pole * |constant| else 0) := by
    apply (norm_sum_le _ _).trans
    apply sum_le_sum
    intro selected member
    simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    exact row selected member
  have emptyContribution : (∑ selected ∈ fixed.powerset, if selected = ∅ then pole * |constant| else 0) =
      pole * |constant| := by
    rw [sum_eq_single ∅]
    · simp
    · intro selected _ ne
      simp [ne]
    · simp
  refine (mul_le_mul_of_nonneg_left estimate densityNN).trans ?_
  rw [sum_add_distrib, ← mul_sum, emptyContribution]
  calc
    _ = bodyPrice * mass + moment + pole * density * |constant| := by
      rw [mul_add, mul_left_comm density, balance, mul_one]
      ring
    _ ≤ bodyPrice * mass + moment + pole * density * mass :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left constLe (mul_nonneg poleNonnegative densityNN))
    _ = _ := by ring

#print axioms centralEarly_terminalLinear_norm_le

end
end UnifiedSievePilot
