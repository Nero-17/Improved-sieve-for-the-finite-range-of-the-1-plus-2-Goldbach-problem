import OrdinaryTerminalArithmetic

namespace UnifiedSievePilot

open Finset Real
open scoped Classical

noncomputable section

private def survival (p : ℕ) : ℝ := 1 - 1 / ((p : ℝ) - 1)

private theorem survival_bounds {p : ℕ} (above : 2 < p) : 0 ≤ survival p ∧ survival p ≤ 1 := by
  have realAbove : (2 : ℝ) < p := by exact_mod_cast above
  unfold survival
  exact ⟨sub_nonneg.mpr ((div_le_one (by linarith)).mpr (by linarith)),
    sub_le_self _ (div_nonneg zero_le_one (by linarith))⟩

/-- The actual normalization and the four-prime head use only containment
in a verified finite reference prime set. -/
theorem ordinaryTerminalVolume_of_support {N : ℕ} (reference : Finset ℕ)
    (referenceOdd : ∀ p ∈ reference, 2 < p) (contained : sievePrimes N ⊆ reference)
    {volumeLower tailLower : ℝ} (tailPositive : 0 < tailLower)
    (volume : volumeLower ≤ ∏ p ∈ reference, (1 - 1 / ((p : ℝ) - 1)))
    (tail : tailLower ≤ ∏ p ∈ reference.filter (fun p => ¬p ≤ 11), (1 - 1 / ((p : ℝ) - 1))) :
    ((N : ℝ) / 6) * volumeLower ≤ sieveScale N ∧
    ((N : ℝ) / 6) * terminalSquareHeadVolume N ≤ (1 / tailLower) * sieveScale N := by
  let physicalTail := (sievePrimes N).filter (fun p => ¬p ≤ 11)
  have volumeComparison : (∏ p ∈ reference, survival p) ≤ ∏ p ∈ sievePrimes N, survival p :=
    prod_le_prod_of_subset_of_le_one₀ contained
      (fun p member => (survival_bounds (referenceOdd p member)).1)
      (fun p member _ => (survival_bounds (referenceOdd p member)).2)
  have tailIncluded : physicalTail ⊆ reference.filter (fun p => ¬p ≤ 11) := by
    intro p member
    obtain ⟨physical, above⟩ := mem_filter.mp member
    exact mem_filter.mpr ⟨contained physical, above⟩
  have tailComparison : (∏ p ∈ reference.filter (fun p => ¬p ≤ 11), survival p) ≤
      ∏ p ∈ physicalTail, survival p :=
    prod_le_prod_of_subset_of_le_one₀ tailIncluded
      (fun p member => (survival_bounds (referenceOdd p (mem_filter.mp member).1)).1)
      (fun p member _ => (survival_bounds (referenceOdd p (mem_filter.mp member).1)).2)
  change tailLower ≤ ∏ p ∈ reference.filter (fun p => ¬p ≤ 11), survival p at tail
  have headPositive : 0 ≤ ((N : ℝ) / 6) * terminalSquareHeadVolume N := by
    apply mul_nonneg (by positivity)
    unfold terminalSquareHeadVolume
    exact prod_nonneg (fun p member => (survival_bounds (referenceOdd p (contained (mem_filter.mp member).1))).1)
  have split : sieveScale N = ((N : ℝ) / 6) *
      (terminalSquareHeadVolume N * ∏ p ∈ physicalTail, survival p) := by
    unfold sieveScale terminalSquareHeadVolume physicalTail
    change ((N : ℝ) / 6) * (∏ p ∈ sievePrimes N, survival p) =
      ((N : ℝ) / 6) * ((∏ p ∈ (sievePrimes N).filter (· ≤ 11), survival p) *
        ∏ p ∈ (sievePrimes N).filter (fun p => ¬p ≤ 11), survival p)
    exact congrArg (fun product : ℝ => ((N : ℝ) / 6) * product)
      (prod_filter_mul_prod_filter_not (sievePrimes N) (· ≤ 11) survival).symm
  constructor
  · unfold sieveScale
    exact mul_le_mul_of_nonneg_left (volume.trans volumeComparison) (by positivity)
  · have productBound := mul_le_mul_of_nonneg_left (tail.trans tailComparison) headPositive
    rw [split, ← mul_assoc ((N : ℝ) / 6)]
    have bound := (le_div_iff₀ tailPositive).mpr productBound
    exact bound.trans_eq (by ring)

#print axioms ordinaryTerminalVolume_of_support

end

end UnifiedSievePilot
