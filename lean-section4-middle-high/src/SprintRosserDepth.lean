import SprintRosserContinuous
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.Linarith

namespace UnifiedSievePilot

open MeasureTheory Set

noncomputable section

/-- At the test two positions before rejection, the preceding labels and
the triple-weighted tested label already contribute `rank+1` copies of the
positive floor. The passing inequality forces finite depth. -/
theorem continuousFirstRejectionDomain_empty_of_depth (startsTested : Bool) (rank : ℕ)
    (level lower upper : ℝ) (atLeastTwo : 2 ≤ rank)
    (large : level ≤ ((rank : ℝ) + 1) * lower) :
    continuousFirstRejectionDomain startsTested rank level lower upper = ∅ := by
  classical
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro labels ⟨bounded, _, earlier, tested, _⟩
  let position : Fin (rank + 1) := ⟨rank - 2, by omega⟩
  have earlierIndex : (position : ℕ) < rank := by dsimp [position]; omega
  have earlierTested : rosserLevelTested startsTested position := by
    unfold rosserLevelTested at tested ⊢
    dsimp [position]
    omega
  have passed := earlier position earlierIndex earlierTested
  have sumLower : ((position : ℕ) : ℝ) * lower ≤
      ∑ j : Fin (rank + 1), if j < position then labels j else 0 := by
    calc
      _ = ∑ j ∈ Finset.Iio position, lower := by simp
      _ ≤ ∑ j ∈ Finset.Iio position, labels j := Finset.sum_le_sum (fun j _ => (bounded j).1)
      _ = _ := by
        rw [← Finset.sum_filter]
        congr 1
        ext j
        simp
  have count : (rank : ℝ) = ((position : ℕ) : ℝ) + 2 := by
    exact_mod_cast (show rank = (position : ℕ) + 2 by dsimp [position]; omega)
  have minimum : ((rank : ℝ) + 1) * lower ≤ rosserTestValue labels position := by
    rw [count]
    unfold rosserTestValue
    linarith only [sumLower, (bounded position).1]
  exact (not_lt_of_ge (large.trans minimum)) passed

theorem continuousFirstRejectionAtRank_zero_of_depth (startsTested : Bool) (rank : ℕ)
    (level lower upper : ℝ) (atLeastTwo : 2 ≤ rank)
    (large : level ≤ ((rank : ℝ) + 1) * lower) :
    continuousFirstRejectionAtRank startsTested rank level lower upper = 0 := by
  unfold continuousFirstRejectionAtRank
  rw [continuousFirstRejectionDomain_empty_of_depth startsTested rank level lower upper atLeastTwo large]
  simp

theorem continuousFirstRejectionMass_eq_depthSum (startsTested : Bool) (depth : ℕ)
    (level lower upper : ℝ) (lowerNonnegative : 0 ≤ lower) (atLeastTwo : 2 ≤ depth)
    (large : level ≤ ((depth : ℝ) + 1) * lower) :
    continuousFirstRejectionMass startsTested level lower upper =
      ∑ rank ∈ Finset.range depth, continuousFirstRejectionAtRank startsTested rank level lower upper := by
  unfold continuousFirstRejectionMass
  apply tsum_eq_sum
  intro rank outside
  have rankLower : depth ≤ rank := Nat.le_of_not_gt (fun less => outside (Finset.mem_range.mpr less))
  have rankLowerReal : (depth : ℝ) ≤ rank := by exact_mod_cast rankLower
  exact continuousFirstRejectionAtRank_zero_of_depth startsTested rank level lower upper
    (atLeastTwo.trans rankLower)
    (large.trans (mul_le_mul_of_nonneg_right (by linarith only [rankLowerReal]) lowerNonnegative))

#print axioms continuousFirstRejectionDomain_empty_of_depth
#print axioms continuousFirstRejectionAtRank_zero_of_depth
#print axioms continuousFirstRejectionMass_eq_depthSum

end

end UnifiedSievePilot
