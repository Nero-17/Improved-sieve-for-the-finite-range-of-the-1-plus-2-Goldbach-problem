import SprintOrdinaryAPDeletedPrincipal
import SprintRosserActualBounds

namespace UnifiedSievePilot

open Finset Real
open scoped Classical

noncomputable section

/-- Continuous first-rejection bounds for the principal of the actual
ordinary progressions, including all automatically deleted primes. -/
theorem ordinaryAPRosser_principal_physical_bounds {N : ℕ} (positive : 0 < N)
    (lengthPositive : 0 < log (N : ℝ)) (level : ℝ)
    (aboveHead : (7 : ℝ) < exp ((3 / 32 : ℝ) * log (N : ℝ))) :
    let length := log (N : ℝ)
    let cutoff := exp ((3 / 32 : ℝ) * length)
    let coordinates := ordinaryPrimePrefix ⌊cutoff⌋₊
    let floor := ordinaryPrimeVolumeBefore cutoff / (5 / 16 : ℝ)
    1 - (continuousFirstRejectionMass false (level / ((3 / 32 : ℝ) * length)) floor 1).toReal ≤
        ordinaryAPRosserNormalized N coordinates .lower level ∧
      ordinaryAPRosserNormalized N coordinates .upper level ≤
        1 + (continuousFirstRejectionMass true (level / ((3 / 32 : ℝ) * length)) floor 1).toReal := by
  intro length cutoff coordinates floor
  have geometric := averagedPrincipalRosser_ordinary_physical_bounds positive lengthPositive level aboveHead
  have deleted := ordinaryAPRosser_principal_deleted_bounds N coordinates level
  exact ⟨geometric.1.trans deleted.2, deleted.1.trans geometric.2⟩

set_option maxHeartbeats 1000000 in
/-- The continuous root principal furnishes a bound for the actually pruned
physical ordinary column with the signed AP error kept in place. -/
theorem ordinaryPrunedSievedColumn_root_continuous_lower {N : ℕ} (even : Even N) (positive : 0 < N)
    (lengthPositive : 0 < log (N : ℝ))
    (aboveHead : (7 : ℝ) < exp ((3 / 32 : ℝ) * log (N : ℝ))) (bases : Finset ℕ) :
    let length := log (N : ℝ)
    let cutoff := exp ((3 / 32 : ℝ) * length)
    let coordinates := ordinaryPrimePrefix ⌊cutoff⌋₊
    let floor := ordinaryPrimeVolumeBefore cutoff / (5 / 16 : ℝ)
    let level := ordinaryUnmarkedLevel length
    (1 - (continuousFirstRejectionMass false (level / ((3 / 32 : ℝ) * length)) floor 1).toReal) *
          sieveScale N + ordinaryRosserAPError N 1 bases coordinates .lower level ≤
      ordinaryPrunedSievedColumn N 1 bases := by
  intro length cutoff coordinates floor level
  refine le_trans ?_ (ordinaryPrunedSievedColumn_root_principal_lower even lengthPositive aboveHead.le bases coordinates)
  apply add_le_add_left
  apply mul_le_mul_of_nonneg_right _ (sieveScale_pos positive).le
  exact (ordinaryAPRosser_principal_physical_bounds positive lengthPositive level aboveHead).1

set_option maxHeartbeats 1000000 in
/-- The analogous true low-mark bound, including its actual local mark
density and the signed pruned remainder. -/
theorem ordinaryPrunedSievedColumn_mark_continuous_upper {N mark : ℕ} (even : Even N) (positive : 0 < N)
    (lengthPositive : 0 < log (N : ℝ))
    (aboveHead : (7 : ℝ) < exp ((3 / 32 : ℝ) * log (N : ℝ)))
    (prime : mark.Prime) (above : exp ((3 / 32 : ℝ) * log (N : ℝ)) < (mark : ℝ)) (bases : Finset ℕ) :
    let length := log (N : ℝ)
    let cutoff := exp ((3 / 32 : ℝ) * length)
    let coordinates := ordinaryPrimePrefix ⌊cutoff⌋₊
    let floor := ordinaryPrimeVolumeBefore cutoff / (5 / 16 : ℝ)
    let level := ordinaryMarkedLevel length mark
    ordinaryPrunedSievedColumn N mark bases ≤
      ordinaryLocalDensity N mark *
        (1 + (continuousFirstRejectionMass true (level / ((3 / 32 : ℝ) * length)) floor 1).toReal) *
        sieveScale N + ordinaryRosserAPError N mark bases coordinates .upper level := by
  intro length cutoff coordinates floor level
  refine le_trans (ordinaryPrunedSievedColumn_mark_principal_upper even lengthPositive aboveHead.le prime above bases coordinates) ?_
  apply add_le_add_left
  apply mul_le_mul_of_nonneg_right _ (sieveScale_pos positive).le
  have markLarge : (7 : ℝ) < mark := aboveHead.trans above
  have nonnegative : 0 ≤ ordinaryLocalDensity N mark := by
    unfold ordinaryLocalDensity rootPrimeDensity
    split
    · exact div_nonneg zero_le_one (by linarith)
    · exact le_rfl
  apply mul_le_mul_of_nonneg_left _ nonnegative
  exact (ordinaryAPRosser_principal_physical_bounds positive lengthPositive level aboveHead).2

#print axioms ordinaryAPRosser_principal_physical_bounds
#print axioms ordinaryPrunedSievedColumn_root_continuous_lower
#print axioms ordinaryPrunedSievedColumn_mark_continuous_upper

end

end UnifiedSievePilot
