import SprintTailLowMarkNumerics
import SprintTailOrdinaryAPContinuous
import SprintTailClassicalRosser

namespace UnifiedSievePilot

open Chen.LinearSieve Finset MeasureTheory Real Set
open scoped Classical

noncomputable section

set_option maxHeartbeats 1500000 in
/-- Assemble the actual ordinary low net from the exact continuous Rosser
comparison, the calibrated integral, and the separate Abel and AP errors. -/
theorem sprintTailOrdinaryLowNet_of_classical_abelFee {N : ℕ} (even : Even N)
    (positive : 0 < N) (lengthPositive : 0 < log (N : ℝ))
    (aboveHead : (7 : ℝ) < exp ((3 / 32) * log (N : ℝ))) (bases : Finset ℕ)
    (distributionError markFee : ℝ)
    (markAbel :
      (∑ mark ∈ ordinaryPrunedLowMarkIndices N, ordinaryLocalDensity N mark *
        tailClassicalMarkNumerator (log (mark : ℝ) / log (N : ℝ))) / 2 ≤
      (∫ mark in (3 / 32 : ℝ)..(21 / 80), tailClassicalLowMarkDensity mark) +
        markFee)
    (distribution :
      let length := log (N : ℝ)
      let coordinates := ordinaryPrimePrefix ⌊exp ((3 / 32) * length)⌋₊;
      -(distributionError * sieveScale N) ≤
        ordinaryRosserAPError N 1 bases coordinates .lower (ordinaryUnmarkedLevel length) -
          (∑ mark ∈ ordinaryPrunedLowMarkIndices N,
            ordinaryRosserAPError N mark bases coordinates .upper (ordinaryMarkedLevel length mark)) / 2) :
    (0.4065696748 - distributionError - markFee) * sieveScale N ≤
      sprintTailOrdinaryLowNet N bases (ordinaryPrimePrefix ⌊exp ((3 / 32) * log (N : ℝ))⌋₊) := by
  let length := log (N : ℝ)
  let cutoff := exp ((3 / 32) * length)
  let coordinates := ordinaryPrimePrefix ⌊cutoff⌋₊
  let floor := ordinaryPrimeVolumeBefore cutoff / (5 / 16 : ℝ)
  let rootLevel := ordinaryUnmarkedLevel length
  let markLevel := ordinaryMarkedLevel length
  let lowMarks := ordinaryPrunedLowMarkIndices N
  let rootGap := (continuousFirstRejectionMass false (rootLevel / ((3 / 32 : ℝ) * length)) floor 1).toReal
  let markedGap (mark : ℕ) :=
    (continuousFirstRejectionMass true (markLevel mark / ((3 / 32 : ℝ) * length)) floor 1).toReal
  let markedPrincipal := (∑ mark ∈ lowMarks, ordinaryLocalDensity N mark * (1 + markedGap mark)) / 2
  let apError := ordinaryRosserAPError N 1 bases coordinates .lower rootLevel -
    (∑ mark ∈ lowMarks, ordinaryRosserAPError N mark bases coordinates .upper (markLevel mark)) / 2
  have lengthNonzero : length ≠ 0 := lengthPositive.ne'
  have floorPositive : 0 < floor := div_pos (ordinaryPrimeVolumeBefore_pos _) (by norm_num)
  have rootComparison : lowerLinearSieveFunction (76 / 15) ≤ 1 - rootGap := by
    have scale : rootLevel / ((3 / 32 : ℝ) * length) = 76 / 15 := by
      unfold rootLevel ordinaryUnmarkedLevel
      field_simp [lengthNonzero]
      <;> ring
    unfold rootGap
    rw [scale]
    have bound := continuousFirstRejectionMass_lower_linearSieve floorPositive (by norm_num : (2 : ℝ) ≤ 76 / 15)
    linarith only [bound]
  have markedComparison : markedPrincipal ≤
      (∑ mark ∈ lowMarks, ordinaryLocalDensity N mark * tailClassicalMarkNumerator (log (mark : ℝ) / length)) / 2 := by
    unfold markedPrincipal
    apply div_le_div_of_nonneg_right _ (by norm_num)
    apply sum_le_sum
    intro mark member
    obtain ⟨source, markUpper⟩ := mem_filter.mp member
    obtain ⟨_, prime, above, _⟩ := mem_filter.mp source
    have markLarge : (7 : ℝ) < mark := aboveHead.trans above
    have markerPositive : (0 : ℝ) < mark := Nat.cast_pos.mpr prime.pos
    have markDensityNonnegative : 0 ≤ ordinaryLocalDensity N mark := by
      unfold ordinaryLocalDensity rootPrimeDensity
      split
      · exact div_nonneg zero_le_one (by linarith)
      · exact le_rfl
    have logUpper := (log_le_iff_le_exp markerPositive).mpr markUpper
    have fractionUpper : log (mark : ℝ) / length ≤ 21 / 80 := (div_le_iff₀ lengthPositive).mpr logUpper
    have levelScale : markLevel mark / ((3 / 32 : ℝ) * length) =
        (19 / 40 - log (mark : ℝ) / length) / (3 / 32) := by
      unfold markLevel ordinaryMarkedLevel ordinaryUnmarkedLevel
      field_simp [lengthNonzero]
      <;> ring
    apply mul_le_mul_of_nonneg_left _ markDensityNonnegative
    unfold markedGap tailClassicalMarkNumerator
    rw [levelScale]
    have bound := continuousFirstRejectionMass_upper_linearSieve floorPositive (show
      (1 : ℝ) < (19 / 40 - log (mark : ℝ) / length) / (3 / 32) by linarith only [fractionUpper])
    linarith only [bound]
  have normalized : 0.4065696748 - markFee ≤ 1 - rootGap - markedPrincipal := by
    have baseline := tailClassicalLowMarkNet_lower
    unfold tailClassicalLowMarkNet at baseline
    change (∑ mark ∈ lowMarks, ordinaryLocalDensity N mark *
      tailClassicalMarkNumerator (log (mark : ℝ) / length)) / 2 ≤ _ at markAbel
    linarith only [baseline, rootComparison, markedComparison, markAbel]
  have physical := sprintTailOrdinaryLowNet_ge_continuous even positive lengthPositive aboveHead bases
  change (1 - rootGap - markedPrincipal) * sieveScale N + apError ≤ _ at physical
  change -(distributionError * sieveScale N) ≤ apError at distribution
  have normalizedScaled := mul_le_mul_of_nonneg_right normalized (sieveScale_pos positive).le
  calc
    _ ≤ (1 - rootGap - markedPrincipal) * sieveScale N + apError := by
      nlinarith only [normalizedScaled, distribution]
    _ ≤ _ := physical

theorem sprintTailOrdinaryLowNet_of_classical_abel {N : ℕ} (even : Even N)
    (positive : 0 < N) (lengthPositive : 0 < log (N : ℝ))
    (aboveHead : (7 : ℝ) < exp ((3 / 32) * log (N : ℝ))) (bases : Finset ℕ)
    (distributionError : ℝ)
    (markAbel :
      (∑ mark ∈ ordinaryPrunedLowMarkIndices N, ordinaryLocalDensity N mark *
        tailClassicalMarkNumerator (log (mark : ℝ) / log (N : ℝ))) / 2 ≤
      (∫ mark in (3 / 32 : ℝ)..(21 / 80), tailClassicalLowMarkDensity mark) +
        sprintTailOrdinaryLowAbel (log (N : ℝ)))
    (distribution :
      let length := log (N : ℝ)
      let coordinates := ordinaryPrimePrefix ⌊exp ((3 / 32) * length)⌋₊;
      -(distributionError * sieveScale N) ≤
        ordinaryRosserAPError N 1 bases coordinates .lower (ordinaryUnmarkedLevel length) -
          (∑ mark ∈ ordinaryPrunedLowMarkIndices N,
            ordinaryRosserAPError N mark bases coordinates .upper (ordinaryMarkedLevel length mark)) / 2) :
    (0.4065696748 - distributionError - sprintTailOrdinaryLowAbel (log (N : ℝ))) * sieveScale N ≤
      sprintTailOrdinaryLowNet N bases (ordinaryPrimePrefix ⌊exp ((3 / 32) * log (N : ℝ))⌋₊) :=
  sprintTailOrdinaryLowNet_of_classical_abelFee even positive lengthPositive aboveHead bases distributionError
    (sprintTailOrdinaryLowAbel (log (N : ℝ))) markAbel distribution

#print axioms sprintTailOrdinaryLowNet_of_classical_abelFee
#print axioms sprintTailOrdinaryLowNet_of_classical_abel

end

end UnifiedSievePilot
