import SprintOrdinaryAPActualPrincipal

namespace UnifiedSievePilot

open Finset Real
open scoped Classical

noncomputable section

/-- The exact low-mark contribution in the tail receives its continuous
main term and its separate signed pruned AP error. -/
theorem sprintTailOrdinaryLowNet_ge_continuous {N : ℕ} (even : Even N) (positive : 0 < N)
    (lengthPositive : 0 < log (N : ℝ))
    (aboveHead : (7 : ℝ) < exp ((3 / 32 : ℝ) * log (N : ℝ))) (bases : Finset ℕ) :
    let length := log (N : ℝ)
    let cutoff := exp ((3 / 32 : ℝ) * length)
    let coordinates := ordinaryPrimePrefix ⌊cutoff⌋₊
    let floor := ordinaryPrimeVolumeBefore cutoff / (5 / 16 : ℝ)
    let rootLevel := ordinaryUnmarkedLevel length
    let markLevel := ordinaryMarkedLevel length
    let marks := ordinaryPrunedLowMarkIndices N
    (1 - (continuousFirstRejectionMass false (rootLevel / ((3 / 32 : ℝ) * length)) floor 1).toReal -
      (∑ mark ∈ marks, ordinaryLocalDensity N mark *
        (1 + (continuousFirstRejectionMass true (markLevel mark / ((3 / 32 : ℝ) * length)) floor 1).toReal)) / 2) *
        sieveScale N +
      (ordinaryRosserAPError N 1 bases coordinates .lower rootLevel -
        (∑ mark ∈ marks, ordinaryRosserAPError N mark bases coordinates .upper (markLevel mark)) / 2) ≤
      sprintTailOrdinaryLowNet N bases coordinates := by
  intro length cutoff coordinates floor rootLevel markLevel marks
  rw [sprintTailOrdinaryLowNet_eq_AP_principal even lengthPositive aboveHead.le]
  apply add_le_add_left
  apply mul_le_mul_of_nonneg_right _ (sieveScale_pos positive).le
  have root := (ordinaryAPRosser_principal_physical_bounds positive lengthPositive rootLevel aboveHead).1
  have marked :
      (∑ mark ∈ marks, ordinaryLocalDensity N mark * ordinaryAPRosserNormalized N coordinates .upper (markLevel mark)) ≤
        ∑ mark ∈ marks, ordinaryLocalDensity N mark *
          (1 + (continuousFirstRejectionMass true (markLevel mark / ((3 / 32 : ℝ) * length)) floor 1).toReal) := by
    apply sum_le_sum
    intro mark member
    obtain ⟨source, _⟩ := mem_filter.mp member
    obtain ⟨_, _, above, _⟩ := mem_filter.mp source
    have markLarge : (7 : ℝ) < mark := aboveHead.trans above
    have nonnegative : 0 ≤ ordinaryLocalDensity N mark := by
      unfold ordinaryLocalDensity rootPrimeDensity
      split
      · exact div_nonneg zero_le_one (by linarith)
      · exact le_rfl
    exact mul_le_mul_of_nonneg_left
      (ordinaryAPRosser_principal_physical_bounds positive lengthPositive (markLevel mark) aboveHead).2 nonnegative
  exact sub_le_sub root (div_le_div_of_nonneg_right marked (by norm_num))

#print axioms sprintTailOrdinaryLowNet_ge_continuous

end

end UnifiedSievePilot
