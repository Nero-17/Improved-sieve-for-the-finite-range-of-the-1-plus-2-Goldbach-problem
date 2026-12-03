import ChenSections.MiddleRevisedCentralFrequencyHighProjection
import ChenSections.MiddleRevisedCentralFrequencyHighPrice
import ChenSections.MiddleRevisedCentralFrequencyLastColumn
import ChenSections.MiddleRevisedCentralFrequencyFrozenNumbers
import ChenSections.MiddleRevisedCentralFrequencyFrozenUpperNumbers

namespace ChenSections.MiddleRevised

open Finset Real

noncomputable section

def commonFrequencyHighBlockNormSum {N : ℕ} (lengthLower : 90 ≤ log (N : ℝ)) (height : ℝ) : ℝ :=
  ∑ selected ∈ upperSwitchSelbergHeadPrimes.powerset,
    ∑ pair ∈ upperSwitchSelbergHighPairs N (log (N : ℝ)) selected,
      ‖upperSwitchSelbergSpectralBlockValue N selected pair (upperSwitchSelbergNonprincipalCharacters selected pair)
        (fun χ => commonFrequencyHighColumnProduct lengthLower pair.r height (fun p => χ p))‖

theorem commonFrequency_highBlockNormSum_nonneg {N : ℕ} (lengthLower : 90 ≤ log (N : ℝ)) (height : ℝ) :
    0 ≤ commonFrequencyHighBlockNormSum lengthLower height := by
  unfold commonFrequencyHighBlockNormSum
  exact Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => norm_nonneg _))

theorem commonFrequency_high_conductor_log_nonneg {length : ℝ} (lengthLower : 90 ≤ length) :
    0 ≤ log (105 * upperSwitchSelbergLevel length ^ 2) := by
  have level : 1 ≤ upperSwitchSelbergLevel length := by
    unfold upperSwitchSelbergLevel
    exact one_le_exp_iff.mpr (by linarith)
  apply log_nonneg
  have square : (1 : ℝ) ≤ upperSwitchSelbergLevel length ^ 2 := by
    rw [← one_pow 2]
    exact pow_le_pow_left₀ zero_le_one level 2
  calc
    (1 : ℝ) ≤ 105 * 1 := by norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left square (by norm_num)

/-- The normalized pointwise majorant for the actual high part of the Selberg square. -/
theorem commonFrequency_physical_high_frequency_full_le [GeneralizedRiemannHypothesis] {N : ℕ}
    {anchor shortMass longMass longCharge upperCharge longSlope upperSlope offset slope : ℝ}
    (tail : 280 ≤ log (N : ℝ))
    (anchorLower : 90 ≤ anchor) (ordered : anchor ≤ log (N : ℝ))
    (shortMassPos : 0 < shortMass)
    (shortCap : ∀ r, (∑ p ∈ commonFrequencyShortEnergyPrimes N r,
      ((commonFrequencyShortWindow (anchorLower.trans ordered)).ramp (log (p : ℝ))) ^ 2 / (p : ℝ)) ≤ shortMass)
    (longCap : (∑ p ∈ commonFrequencyLongDifferencePrimes N,
      ((commonFrequencyLongWindow (anchorLower.trans ordered)).ramp (log (p : ℝ)) -
        (commonFrequencyUpperWindow (anchorLower.trans ordered)).ramp (log (p : ℝ))) ^ 2 / (p : ℝ)) ≤ longMass)
    (longChargeNonneg : 0 ≤ longCharge) (upperChargeNonneg : 0 ≤ upperCharge)
    (longChargeBound : commonFrequencyFrozenLongCharge anchor anchorLower ≤ longCharge)
    (upperChargeBound : commonFrequencyFrozenUpperCharge anchor anchorLower ≤ upperCharge)
    (longSlopeBound : commonFrequencyFrozenLongSlope anchor ≤ longSlope)
    (upperSlopeBound : commonFrequencyFrozenUpperSlope anchor ≤ upperSlope)
    (offsetNonneg : 0 ≤ offset) (slopeNonneg : 0 ≤ slope)
    (offsetCap : longCharge + 7.322 * longSlope + upperCharge + 1.326 * upperSlope ≤ offset)
    (slopeCap : longSlope + upperSlope ≤ slope) (height : ℝ) :
    let lengthLower := anchorLower.trans ordered
    let length := log (N : ℝ)
    let ell := log (105 * upperSwitchSelbergLevel length ^ 2)
    upperSwitchSelbergLargeCorrection N 7 * commonFrequencyHighBlockNormSum lengthLower height ≤
      (8 * upperSwitchSelbergHeadDensity N) * commonFrequencyHighConductorFactor length anchor shortMass *
        sqrt (shortMass * longMass) * (offset + slope * (ell + log (4 + |height|))) := by
  intro lengthLower length ell
  let lastCap := offset + slope * (ell + log (4 + |height|))
  have NPos : 0 < N := by
    by_contra! nonpositive
    have zero : N = 0 := by omega
    have lower := anchorLower.trans ordered
    norm_num [zero] at lower
  have logHeight : 0 ≤ log (4 + |height|) := log_nonneg (by linarith only [abs_nonneg height])
  have ellNonneg : 0 ≤ ell := commonFrequency_high_conductor_log_nonneg lengthLower
  have lastNonneg : 0 ≤ lastCap :=
    add_nonneg offsetNonneg (mul_nonneg slopeNonneg (add_nonneg ellNonneg logHeight))
  have onlyLast : ∀ {q : ℕ}, 0 < q → (q : ℝ) ≤ 105 * upperSwitchSelbergLevel length ^ 2 →
      ∀ χ : DirichletCharacter ℂ q, 1 < χ.conductor →
        ‖Section4Windows.primeColumn ((range N).filter Nat.Prime)
          (fun x => (commonFrequencyLongWindow lengthLower).ramp x + (commonFrequencyUpperWindow lengthLower).ramp x)
          height χ‖ ≤ lastCap := by
    intro q qPos modulus χ conductor
    let : NeZero q := ⟨qPos.ne'⟩
    have bound := commonFrequency_high_lastColumn_le χ conductor NPos anchorLower ordered modulus
      longChargeNonneg upperChargeNonneg longChargeBound upperChargeBound longSlopeBound upperSlopeBound height
    exact bound.trans (add_le_add offsetCap (mul_le_mul_of_nonneg_right slopeCap (add_nonneg ellNonneg logHeight)))
  have grouped := commonFrequency_actual_high_group_total_full_le tail lengthLower anchorLower ordered
    shortMassPos lastNonneg height
    (fun r _ => shortCap r) longCap onlyLast
  have physical := commonFrequency_physical_high_blocks_le lengthLower height
  have productPos := (upperSwitchSelbergLargeCorrection_pos N 7).le
  calc
    _ ≤ upperSwitchSelbergLargeCorrection N 7 * ((8 * upperSwitchSelbergHeadDensity N) *
        (∑ group ∈ commonFrequencyHighGroups N length, commonFrequencyHighGroupWeight N group *
          commonFrequencyActualHighGroupValue lengthLower (commonFrequencyHeadModulus group.1)
            group.2.1 group.2.2.1 group.2.2.2 height)) := mul_le_mul_of_nonneg_left physical productPos
    _ ≤ (8 * upperSwitchSelbergHeadDensity N) * (commonFrequencyHighConductorFactor length anchor shortMass *
        (lastCap * sqrt (shortMass * longMass))) := by
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left grouped (mul_nonneg (by norm_num) (upperSwitchSelbergHeadDensity_pos N).le)
    _ = _ := by unfold lastCap; ring

theorem commonFrequency_physical_high_frequency_oneHundredFive_full_le [GeneralizedRiemannHypothesis] {N : ℕ}
    (tail : 280 ≤ log (N : ℝ))
    (shortCap : ∀ r, (∑ p ∈ commonFrequencyShortEnergyPrimes N r,
      ((commonFrequencyShortWindow ((by norm_num : (90 : ℝ) ≤ 280).trans tail)).ramp (log (p : ℝ))) ^ 2 / (p : ℝ)) ≤ 1.33217)
    (longCap : (∑ p ∈ commonFrequencyLongDifferencePrimes N,
      ((commonFrequencyLongWindow ((by norm_num : (90 : ℝ) ≤ 280).trans tail)).ramp (log (p : ℝ)) -
        (commonFrequencyUpperWindow ((by norm_num : (90 : ℝ) ≤ 280).trans tail)).ramp (log (p : ℝ))) ^ 2 / (p : ℝ)) ≤ 0.31234)
    (height : ℝ) :
    let length := log (N : ℝ)
    let ell := log (105 * upperSwitchSelbergLevel length ^ 2)
    upperSwitchSelbergLargeCorrection N 7 * commonFrequencyHighBlockNormSum ((by norm_num : (90 : ℝ) ≤ 105).trans ((by norm_num : (105 : ℝ) ≤ 280).trans tail)) height ≤
      (8 * upperSwitchSelbergHeadDensity N) * commonFrequencyHighConductorFactor length 105 1.33217 *
        sqrt (1.33217 * 0.31234) * (2.154 + 0.34506 * (ell + log (4 + |height|))) :=
  commonFrequency_physical_high_frequency_full_le (anchor := 105) (shortMass := 1.33217) (longMass := 0.31234)
    tail (by norm_num) ((by norm_num : (105 : ℝ) ≤ 280).trans tail) (by norm_num) shortCap longCap
    (by norm_num) (by norm_num) commonFrequency_frozenLongNumbers_oneHundredFive.1 commonFrequency_frozenUpperNumbers_oneHundredFive.1
    commonFrequency_frozenLongNumbers_oneHundredFive.2 commonFrequency_frozenUpperNumbers_oneHundredFive.2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) height

#print axioms commonFrequency_physical_high_frequency_oneHundredFive_full_le

end

end ChenSections.MiddleRevised
