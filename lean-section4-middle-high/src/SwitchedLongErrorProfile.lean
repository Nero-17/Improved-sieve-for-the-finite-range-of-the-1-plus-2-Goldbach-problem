import ChenSections.MiddleRevisedReciprocalMonotone
import SwitchedLongCaps
import Mathlib.Analysis.Real.Pi.Bounds

namespace UnifiedSievePilot

open Real ChenSections.MiddleRevised

noncomputable section

/-- The one-sided reciprocal-prime discrepancy profile in log coordinates. -/
def switchedLongDiscrepancyCharge (start : ℝ) : ℝ :=
  if start < 10 * log 10 then
    max (1.95 * exp (-start / 2) / start +
      (2 * (10 * log 10) + 6) * exp (-(10 * log 10) / 2) / (8 * π))
      ((3 * (10 * log 10) + 6) * exp (-(10 * log 10) / 2) / (8 * π))
  else (3 * start + 6) * exp (-start / 2) / (8 * π)

theorem switchedLongDiscrepancyCharge_antitone {start left : ℝ}
    (positive : 0 < start) (ordered : start ≤ left) :
    switchedLongDiscrepancyCharge left ≤ switchedLongDiscrepancyCharge start := by
  by_cases startBelow : start < 10 * log (10 : ℝ)
  · by_cases leftBelow : left < 10 * log (10 : ℝ)
    · simp only [switchedLongDiscrepancyCharge, ite_eq_left startBelow, ite_eq_left leftBelow]
      exact max_le_max (add_le_add (finite_reciprocal_charge_antitone positive ordered) le_rfl) le_rfl
    · simp only [switchedLongDiscrepancyCharge, ite_eq_left startBelow, ite_eq_right leftBelow]
      exact (schoenfeld_reciprocal_charge_antitone (positive.le.trans startBelow.le)
        (le_of_not_gt leftBelow)).trans (le_max_right _ _)
  · have leftAbove : ¬left < 10 * log (10 : ℝ) :=
      not_lt_of_ge ((le_of_not_gt startBelow).trans ordered)
    simp only [switchedLongDiscrepancyCharge, ite_eq_right startBelow, ite_eq_right leftAbove]
    exact schoenfeld_reciprocal_charge_antitone positive.le ordered

theorem switchedLongDiscrepancyCharge_nonneg {start : ℝ} (positive : 0 < start) :
    0 ≤ switchedLongDiscrepancyCharge start := by
  unfold switchedLongDiscrepancyCharge
  split
  · rename_i startBelow
    have crossingPositive : 0 < 10 * log (10 : ℝ) := positive.trans startBelow
    exact (show 0 ≤ (3 * (10 * log (10 : ℝ)) + 6) * exp (-(10 * log 10) / 2) /
      (8 * π) by positivity).trans (le_max_right _ _)
  · positivity

set_option maxRecDepth 15000
set_option maxHeartbeats 0

theorem switchedPilot_longLogTen : (2.302 : ℝ) ≤ log 10 ∧ log 10 ≤ 2.303 := by
  have enclosure := ordinaryRationalLog_sound (input := 10) (scale := 3) (by decide) 10
  have checkedLower : (2.302 : ℚ) ≤ (ordinaryRationalLog 10 3 10).1 := by decide +kernel
  have checkedUpper : (ordinaryRationalLog 10 3 10).2 ≤ (2.303 : ℚ) := by decide +kernel
  obtain ⟨lower, upper⟩ := enclosure
  have lowerBound := (Rat.cast_le (K := ℝ)).mpr checkedLower
  have upperBound := (Rat.cast_le (K := ℝ)).mpr checkedUpper
  push_cast at lowerBound upperBound
  norm_num at lower upper
  exact ⟨lowerBound.trans lower, upper.trans upperBound⟩

private theorem pilotLong_expCrossing : exp (-(10 * log (10 : ℝ)) / 2) = 1 / 100000 := by
  rw [show (-(10 * log (10 : ℝ)) / 2) = -(↑(5 : ℕ) * log 10) by push_cast; ring, exp_neg,
    exp_nat_mul, exp_log (by norm_num : 0 < (10 : ℝ))]
  norm_num

private theorem pilotLong_piLower : (3.141 : ℝ) ≤ π := by
  linarith only [Real.pi_gt_d6]

private theorem pilotLong_chargeUpper {gate expUpper target : ℝ}
    (positive : 0 < gate) (below : gate < 23.02)
    (expBound : exp (-gate / 2) ≤ expUpper)
    (targetLarge : 1.95 * expUpper / gate + (2 * 23.03 + 6) * (1 / 100000) / (8 * 3.141) ≤ target)
    (tailSmall : (3 * 23.03 + 6) * (1 / 100000) / (8 * 3.141) ≤ target) :
    switchedLongDiscrepancyCharge gate ≤ target := by
  have gateBelow : gate < 10 * log (10 : ℝ) := by linarith only [below, switchedPilot_longLogTen.1]
  have crossingBound : (10 : ℝ) * log 10 ≤ 23.03 := by linarith only [switchedPilot_longLogTen.2]
  have density (coefficient : ℝ) (coefficientNonneg : 0 ≤ coefficient) :
      (coefficient * (10 * log 10) + 6) * (1 / 100000) / (8 * π) ≤
        (coefficient * 23.03 + 6) * (1 / 100000) / (8 * 3.141) := by
    have numerator := mul_le_mul_of_nonneg_right
      (add_le_add_right (mul_le_mul_of_nonneg_left crossingBound coefficientNonneg) 6)
      (show (0 : ℝ) ≤ 1 / 100000 by norm_num)
    simpa only [add_comm (6 : ℝ)] using
      (div_le_div_of_nonneg_right numerator (show 0 ≤ (8 : ℝ) * π by positivity)).trans
      (div_le_div_of_nonneg_left (by positivity) (by norm_num)
        (mul_le_mul_of_nonneg_left pilotLong_piLower (by norm_num)))
  have finiteTerm := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left expBound (show 0 ≤ (1.95 : ℝ) by norm_num)) positive.le
  rw [switchedLongDiscrepancyCharge, ite_eq_left gateBelow, pilotLong_expCrossing]
  exact max_le (add_le_add finiteTerm (density 2 (by norm_num)) |>.trans targetLarge)
    ((density 3 (by norm_num)).trans tailSmall)

theorem switchedPilot_longGateExpFirst :
    exp (-((31 / 96) * (46.43 : ℝ)) / 2) ≤ 0.00055502 := by
  have enclosure := switchedSpectralNegativeExp_interval (x := 143933 / 19200)
    (lower := 0) (upper := 0.00055502) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by decide +kernel)
  convert enclosure.2 using 1 <;> norm_num

theorem switchedPilot_longGateExpSecond :
    exp (-(((31 / 96 + 65 / 192) / 2) * (46.43 : ℝ)) / 2) ≤ 0.00046296 := by
  have enclosure := switchedSpectralNegativeExp_interval (x := 589661 / 76800)
    (lower := 0) (upper := 0.00046296) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by decide +kernel)
  convert enclosure.2 using 1 <;> norm_num

theorem switchedPilot_longDiscrepancyCharge_first :
    switchedLongDiscrepancyCharge ((31 / 96) * (46.43 : ℝ)) ≤ 0.000093 := by
  exact pilotLong_chargeUpper (by norm_num) (by norm_num) switchedPilot_longGateExpFirst
    (by norm_num) (by norm_num)

theorem switchedPilot_longDiscrepancyCharge_second :
    switchedLongDiscrepancyCharge (((31 / 96 + 65 / 192) / 2) * (46.43 : ℝ)) ≤ 0.0000796 := by
  exact pilotLong_chargeUpper (by norm_num) (by norm_num) switchedPilot_longGateExpSecond
    (by norm_num) (by norm_num)
#print axioms switchedLongDiscrepancyCharge_antitone
#print axioms switchedPilot_longDiscrepancyCharge_first
#print axioms switchedPilot_longDiscrepancyCharge_second

end

end UnifiedSievePilot
