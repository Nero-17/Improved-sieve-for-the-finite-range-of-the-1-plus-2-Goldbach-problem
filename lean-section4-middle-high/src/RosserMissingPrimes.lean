import RosserSandwich

namespace UnifiedSievePilot

noncomputable section

theorem sieveProduct_pos {α : Type*} {density : α → ℝ} {primes : List α}
    (belowOne : ∀ p ∈ primes, density p < 1) : 0 < sieveProduct density primes := by
  induction primes with
  | nil => simp [sieveProduct]
  | cons p primes ih =>
    exact mul_pos (sub_pos.mpr (belowOne p (by simp)))
      (ih fun q member => belowOne q (List.mem_cons_of_mem _ member))

private theorem normalizedRejection_cons {α : Type*} (density : α → ℝ)
    (passes : List α → α → Bool) (p : α) (ps selected : List α)
    (tailPositive : 0 < sieveProduct density ps) :
    (rejectedMass density passes (p :: ps) selected).1 / sieveProduct density (p :: ps) =
      ((rejectedMass density passes ps selected).1 / sieveProduct density ps +
        density p * (if passes selected p then
          (rejectedMass density passes ps (p :: selected)).2 / sieveProduct density ps else 1)) /
        (1 - density p) ∧
    (rejectedMass density passes (p :: ps) selected).2 / sieveProduct density (p :: ps) =
      ((rejectedMass density passes ps selected).2 / sieveProduct density ps +
        density p * ((rejectedMass density passes ps (p :: selected)).1 / sieveProduct density ps)) /
        (1 - density p) := by
  constructor
  · cases test : passes selected p <;> simp only [sieveProduct, rejectedMass, test, Bool.false_eq_true,
      if_false, if_true, ← div_div, add_div, mul_div_assoc, div_self tailPositive.ne'] <;>
      (ring_nf <;> simp [mul_assoc, tailPositive.ne'])
  · simp only [sieveProduct, rejectedMass, ← div_div, add_div, mul_div_assoc] <;> ring

/-- Dividing out the unpruned sieve product makes each first-rejection charge
monotone in the local densities. Zeroing primes therefore improves both bounds. -/
theorem normalizedRosserRejection_mono {α : Type*} {smaller larger : α → ℝ}
    (nonnegative : ∀ p, 0 ≤ smaller p) (ordered : ∀ p, smaller p ≤ larger p)
    (belowOne : ∀ p, larger p < 1)
    (passes : List α → α → Bool) (primes selected : List α) :
    (rejectedMass smaller passes primes selected).1 / sieveProduct smaller primes ≤
      (rejectedMass larger passes primes selected).1 / sieveProduct larger primes ∧
    (rejectedMass smaller passes primes selected).2 / sieveProduct smaller primes ≤
      (rejectedMass larger passes primes selected).2 / sieveProduct larger primes := by
  have smallerBelow : ∀ p, smaller p < 1 := fun p => (ordered p).trans_lt (belowOne p)
  induction primes generalizing selected with
  | nil => simp [rejectedMass, sieveProduct]
  | cons p ps ih =>
    have smallTail : 0 < sieveProduct smaller ps := sieveProduct_pos fun q _ => smallerBelow q
    have largeTail : 0 < sieveProduct larger ps := sieveProduct_pos fun q _ => belowOne q
    have skipNonnegative := rejectedMass_nonneg smaller nonnegative (fun q => (smallerBelow q).le)
      passes ps selected
    have takeNonnegative := rejectedMass_nonneg smaller nonnegative (fun q => (smallerBelow q).le)
      passes ps (p :: selected)
    have skip := ih selected
    have take := ih (p :: selected)
    have largeNonnegative : 0 ≤ larger p := (nonnegative p).trans (ordered p)
    have denominatorSmall : 0 < 1 - larger p := sub_pos.mpr (belowOne p)
    have denominatorOrder : 1 - larger p ≤ 1 - smaller p := sub_le_sub_left (ordered p) 1
    obtain ⟨smallUpper, smallLower⟩ := normalizedRejection_cons smaller passes p ps selected smallTail
    obtain ⟨largeUpper, largeLower⟩ := normalizedRejection_cons larger passes p ps selected largeTail
    have divideMono {left right : ℝ} (hn : 0 ≤ left) (h : left ≤ right) :
        left / (1 - smaller p) ≤ right / (1 - larger p) :=
      (div_le_div_of_nonneg_left hn denominatorSmall denominatorOrder).trans
        (div_le_div_of_nonneg_right h denominatorSmall.le)
    constructor
    · rw [smallUpper, largeUpper]
      cases test : passes selected p <;> simp only [test, Bool.false_eq_true, if_false, if_true]
      · exact divideMono (add_nonneg (div_nonneg skipNonnegative.1 smallTail.le)
          (mul_nonneg (nonnegative p) zero_le_one))
          (add_le_add skip.1 (mul_le_mul_of_nonneg_right (ordered p) zero_le_one))
      · have takeNonnegative := div_nonneg takeNonnegative.2 smallTail.le
        exact divideMono (add_nonneg (div_nonneg skipNonnegative.1 smallTail.le)
          (mul_nonneg (nonnegative p) takeNonnegative))
          (add_le_add skip.1 (mul_le_mul (ordered p) take.2 takeNonnegative largeNonnegative))
    · rw [smallLower, largeLower]
      have takeNonnegative := div_nonneg takeNonnegative.1 smallTail.le
      exact divideMono (add_nonneg (div_nonneg skipNonnegative.2 smallTail.le)
        (mul_nonneg (nonnegative p) takeNonnegative))
        (add_le_add skip.2 (mul_le_mul (ordered p) take.1 takeNonnegative largeNonnegative))

/-- The normalized true lower Rosser bound increases when local densities shrink. -/
theorem lowerRosser_normalized_anti {α : Type*} {smaller larger : α → ℝ}
    (nonnegative : ∀ p, 0 ≤ smaller p) (ordered : ∀ p, smaller p ≤ larger p)
    (belowOne : ∀ p, larger p < 1) (passes : List α → α → Bool)
    (primes selected : List α) :
    (rosserMass larger passes primes selected).2 / sieveProduct larger primes ≤
      (rosserMass smaller passes primes selected).2 / sieveProduct smaller primes := by
  have mono := (normalizedRosserRejection_mono nonnegative ordered belowOne passes primes selected).2
  rw [← (firstRejectionDecomposition smaller passes primes selected).2,
    ← (firstRejectionDecomposition larger passes primes selected).2, sub_div, sub_div,
    div_self (sieveProduct_pos (fun p _ => (ordered p).trans_lt (belowOne p))).ne',
    div_self (sieveProduct_pos (fun p _ => belowOne p)).ne'] at mono
  linarith only [mono]

#print axioms normalizedRosserRejection_mono
#print axioms lowerRosser_normalized_anti

end

end UnifiedSievePilot
