import ChenSections.MiddleRevisedCentralFrequencyAbel
import ChenSections.MiddleRevisedCentralFrequencyWeightedInterval

namespace ChenSections.MiddleRevised

open Finset Real

noncomputable section

/-- The short-column length charge uses the reciprocal version of the actual weighted interval bound. -/
theorem commonFrequency_weighted_tail_reciprocal_le {N : ℕ} {lower upper R : ℝ} (positive : 0 < N)
    (lowerPos : 0 < lower) (ordered : lower ≤ upper) (RPos : 0 < R) (points : Finset ℕ)
    (supported : ∀ n ∈ points, n ∈ upperSwitchSelbergIndices N R ∧ lower < (n : ℝ) ∧ (n : ℝ) ≤ upper) :
    let W := commonFrequencyTailWeight (upperSwitchSelbergLargeCorrection N 7) (log (N : ℝ))
    W * (∑ n ∈ points, commonFrequencySelbergC n / (n : ℝ)) ≤
      0.237 * log (upper / lower) + 1100 * commonFrequencyHarmonicUpper R / lower := by
  intro W
  have WNonneg : 0 ≤ W := (commonFrequency_tail_weight_pos (upperSwitchSelbergLargeCorrection_pos N 7)).le
  have comparison := commonFrequency_reciprocal_affine_prefix_le points (fun n => W * commonFrequencySelbergC n)
    lowerPos ordered (fun n member => (supported n member).2)
    (fun n _ => mul_nonneg WNonneg (commonFrequency_selbergC_nonneg n))
    (density := 0.237) (error := 1100 * commonFrequencyHarmonicUpper R) (fun x xMem => by
      rw [← Finset.mul_sum]
      have inclusion : points.filter (fun n : ℕ => (n : ℝ) ≤ x) ⊆
          (upperSwitchSelbergIndices N R).filter (fun n : ℕ => lower < (n : ℝ) ∧ (n : ℝ) ≤ x) := by
        intro n member
        obtain ⟨inPoints, below⟩ := Finset.mem_filter.mp member
        have facts := supported n inPoints
        exact Finset.mem_filter.mpr ⟨facts.1, facts.2.1, below⟩
      exact (mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg inclusion
        (fun n _ _ => commonFrequency_selbergC_nonneg n)) WNonneg).trans
        (commonFrequency_weighted_tail_interval_le positive lowerPos.le xMem.1 RPos))
  rw [Finset.mul_sum]
  refine le_trans ?_ comparison
  exact Finset.sum_le_sum (fun n _ => by rw [mul_div_assoc])

#print axioms commonFrequency_weighted_tail_reciprocal_le

end

end ChenSections.MiddleRevised
