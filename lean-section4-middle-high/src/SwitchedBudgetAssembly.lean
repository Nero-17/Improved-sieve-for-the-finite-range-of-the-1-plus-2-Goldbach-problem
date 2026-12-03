import SwitchedNormalization
import SwitchedSmallError
import SwitchedTripleReindex

namespace UnifiedSievePilot

open Finset Real

noncomputable section

def switchedAmbientScore (N radius : ℕ) : ℝ :=
  ∑ t ∈ switchedAmbientTriples N, switchedOrderedSummand N radius t.1 t.2.1 t.2.2

def switchedCoreScore (N radius : ℕ) : ℝ :=
  switchedAmbientScore N radius *
    switchedVirtualSurvivalProduct (switchedMissingPrimes N radius).toList

def sampleOmittedRefund (N : ℕ) : ℝ :=
  switchedOmittedHalfMark N (switchedRadius (log (N : ℝ))) * sieveScale N

private theorem switchedOmittedSurvival_pos_pilot {N : ℕ}
    (left : 46.43 ≤ log (N : ℝ)) (right : log (N : ℝ) ≤ 46.67) (radius : ℝ) :
    0 < switchedOmittedSurvival N radius := by
  unfold switchedOmittedSurvival
  apply Finset.prod_pos
  intro p member
  have cutoff : (77 : ℝ) < exp ((3 / 32 : ℝ) * log (N : ℝ)) := by
    convert (switched_pilot_geometry left right).2.2.1 using 2 <;> ring
  have above := cutoff.trans (mem_filter.mp member).2.1
  unfold switchedVirtualSurvival
  exact sub_pos.mpr ((div_lt_one (by linarith)).mpr (by linarith))

private theorem normalized_bound {ambient charge scale virtual omitted allActive : ℝ}
    (virtualPositive : 0 < virtual) (omittedPositive : 0 < omitted)
    (normalize : scale * virtual = allActive * omitted)
    (core : ambient * virtual ≤ charge * allActive) :
    ambient ≤ (charge / omitted) * scale := by
  apply le_of_mul_le_mul_right _ virtualPositive
  calc
    _ ≤ charge * allActive := core
    _ = _ := by
      rw [mul_assoc, normalize, mul_comm allActive omitted, ← mul_assoc,
        div_mul_cancel₀ _ omittedPositive.ne']

private theorem switchedReserve_arithmetic (price scale refund : ℝ) :
    scale / (10 : ℝ) ^ 18 + (price + refund) * scale =
      (price + 1 / (10 : ℝ) ^ 18) * scale + refund * scale := by ring

set_option maxHeartbeats 350000 in
/-- A bound for the true Selberg core before dividing by virtual survival
yields the actual switched price, with precisely the common half-mark
refund and the finite small-complement reserve. -/
theorem switched_pilot_physical_budget {N : ℕ} {charge : ℝ}
    (left : 46.43 ≤ log (N : ℝ)) (right : log (N : ℝ) ≤ 46.67)
    (chargeNonnegative : 0 ≤ charge) (chargeAtMost : charge ≤ 2 / 5)
    (coreBound :
      switchedCoreScore N ⌊switchedRadius (log (N : ℝ))⌋₊ ≤
        charge * (((N : ℝ) / 6) * ordinaryHeadVolume N * switchedAllActiveTailVolume N)) :
    actualSwitchedScore N ≤ (charge + 1 / (10 : ℝ) ^ 18) * sieveScale N + sampleOmittedRefund N := by
  let length := log (N : ℝ)
  let radius := switchedRadius length
  let virtual := switchedVirtualSurvivalProduct (switchedMissingPrimes N ⌊radius⌋₊).toList
  let omitted := switchedOmittedSurvival N radius
  let allActive := ((N : ℝ) / 6) * ordinaryHeadVolume N * switchedAllActiveTailVolume N
  have positive : 0 < length := by
    change 0 < log (N : ℝ)
    linarith only [left]
  have positiveNumber : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num [length] at positive)
  have virtualPositive : 0 < virtual := by
    apply switchedVirtualSurvivalProduct_pos
    intro p member
    have eligible := (mem_filter.mp (Finset.mem_toList.mp member)).1
    exact (by decide : 2 < 11).trans_le (switchedEligiblePrimes_spec eligible).1
  have omittedPositive : 0 < omitted := switchedOmittedSurvival_pos_pilot left right radius
  have normalize : sieveScale N * virtual = allActive * omitted := switchedNormalization_split left right
  have splitCost : switchedAmbientScore N ⌊radius⌋₊ ≤ (charge / omitted) * sieveScale N := by
    exact normalized_bound virtualPositive omittedPositive normalize coreBound
  have omission : charge / omitted ≤ charge + switchedOmittedHalfMark N radius :=
    sample_compensatedCharge_le left right radius chargeNonnegative chargeAtMost
  have cutoff : 3 < exp ((3 / 32) * length) := by
    have bound : (77 : ℝ) < exp ((3 / 32) * length) := by
      convert (switched_pilot_geometry left right).2.2.1 using 2 <;> ring
    linarith only [bound]
  have radiusFloor : 7 ≤ ⌊radius⌋₊ := (Nat.le_floor_iff (switchedRadius_pos length).le).mpr
    ((by norm_num : (7 : ℝ) ≤ 689).trans (switched_pilot_geometry left right).1.le)
  let smallComplement :=
    ∑ p ∈ (siftedPrimeInputs N).filter (fun p => p ≤ ⌊radius⌋₊), quadraticPrimeWeight N p *
      revisedUpperTripleCharge length (N - p)
  let largeComplement :=
    ∑ p ∈ (siftedPrimeInputs N).filter (fun p => ¬p ≤ ⌊radius⌋₊), quadraticPrimeWeight N p *
      switchedPhysicalTripleCharge N ⌊radius⌋₊ p
  have physical : actualSwitchedScore N ≤ smallComplement + largeComplement :=
    actualSwitchedScore_le_physical_budget positive cutoff radiusFloor
  have small : smallComplement ≤ sieveScale N / (10 : ℝ) ^ 18 :=
    switchedSmallComplement_pilot left right
  have ambient : largeComplement ≤ switchedAmbientScore N ⌊radius⌋₊ :=
    switchedPhysicalSum_le_ambient (radius := ⌊radius⌋₊) positiveNumber
  have chargeBound : switchedAmbientScore N ⌊radius⌋₊ ≤
      (charge + switchedOmittedHalfMark N radius) * sieveScale N :=
    splitCost.trans (mul_le_mul_of_nonneg_right omission (sieveScale_pos positiveNumber).le)
  have total : smallComplement + largeComplement ≤
      sieveScale N / (10 : ℝ) ^ 18 + (charge + switchedOmittedHalfMark N radius) * sieveScale N :=
    add_le_add small (ambient.trans chargeBound)
  rw [switchedReserve_arithmetic] at total
  exact physical.trans total

#print axioms switched_pilot_physical_budget

end

end UnifiedSievePilot
