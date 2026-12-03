import SprintCentralAbelMertens
import SwitchedLongErrorProfile

namespace UnifiedSievePilot

open ChenSections ChenSections.MiddleRevised ChenSections.LowerRowProof Filter Real Set
open scoped Topology

private theorem centralAbel_logBillion_le : log (1000000000 : ℝ) ≤ 21 := by
  rw [show (1000000000 : ℝ) = 10 ^ (9 : ℕ) by norm_num, log_pow]
  norm_num
  linarith only [switchedPilot_longLogTen.2]

private theorem centralAbel_crossingFee_le {coefficient : ℝ}
    (lower : 0 ≤ coefficient) :
    (coefficient * log (1000000000 : ℝ) + 6) / (8 * π * sqrt 1000000000) ≤
      (coefficient * 21 + 6) / (8 * 3.14 * 31622) := by
  have piLower : (3.14 : ℝ) ≤ π := by linarith only [pi_gt_d4]
  have sqrtLower : (31622 : ℝ) ≤ sqrt 1000000000 :=
    (le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
  have compared := div_le_div_of_nonneg_right
    (add_le_add_left (mul_le_mul_of_nonneg_left centralAbel_logBillion_le lower) 6)
    (show 0 ≤ 8 * π * sqrt 1000000000 by positivity)
  apply compared.trans
  apply div_le_div_of_nonneg_left (by positivity) (by norm_num)
  exact mul_le_mul
    (mul_le_mul_of_nonneg_left piLower (by norm_num)) sqrtLower (by norm_num) (by positivity)

private theorem centralAbel_finiteLeftFee_le {left : ℝ}
    (lower : 2500000 ≤ left) (upper : left ≤ 10^9) :
    -reciprocalKernel left * (Chebyshev.theta left - left) ≤ 1.95 / (14 * 1580) := by
  have large : 1 < left := (by norm_num : (1 : ℝ) < 2500000).trans_le lower
  have positive := zero_lt_one.trans large
  have sqrtLower : 1580 ≤ sqrt left := (le_sqrt (by norm_num) positive.le).2
    ((by norm_num : (1580 : ℝ)^2 ≤ 2500000).trans lower)
  have powerBelow : (2 : ℝ)^21 ≤ left := (by norm_num : (2 : ℝ)^21 ≤ 2500000).trans lower
  have logBound := log_le_log (by positivity : 0 < (2 : ℝ)^21) powerBelow
  rw [log_pow] at logBound
  norm_num at logBound
  have logLower : 14 ≤ log left := by linarith only [logBound, log_two_gt_d9]
  have kernelNonneg : 0 ≤ reciprocalKernel left := by unfold reciprocalKernel; positivity [log_pos large]
  have leftBound := mul_le_mul_of_nonneg_left (pilot_theta_signed_to_one_billion lower upper).2 kernelNonneg
  calc
    _ = reciprocalKernel left * (left - Chebyshev.theta left) := by ring
    _ ≤ reciprocalKernel left * (1.95 * sqrt left) := leftBound
    _ = 1.95 / (log left * sqrt left) := by
      unfold reciprocalKernel
      field_simp [positive.ne', (log_pos large).ne', (sqrt_pos.mpr positive).ne']
      nlinarith only [sq_sqrt positive.le]
    _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) (by norm_num)
      (mul_le_mul logLower sqrtLower (by norm_num) (by positivity [log_pos large]))

/-- The bound needed for the short-prefix side is already stronger above
2.5 million, directly by the signed finite θ bounds and the sharp tail. -/
theorem centralAbel_harmonic_wide_le [GeneralizedRiemannHypothesis] {left right : ℝ}
    (lower : 2500000 ≤ left) (ordered : left ≤ right) :
    reciprocalPrimeMass left right ≤ log (log right) - log (log left) + 0.00015 := by
  have leftLarge : 1 < left := (by norm_num : (1 : ℝ) < 2500000).trans_le lower
  rcases le_or_gt left (1000000000 : ℝ) with finite | high
  · have finiteLeft := centralAbel_finiteLeftFee_le lower (by norm_num; exact finite)
    rcases le_or_gt right (1000000000 : ℝ) with rightFinite | rightHigh
    · have estimate := reciprocalPrimeMass_le_of_theta_le_self leftLarge ordered
        (fun x member => sub_nonneg.mp
          (pilot_theta_signed_to_one_billion (lower.trans member.1)
            (by norm_num; exact member.2.trans rightFinite)).1) finiteLeft
      exact estimate.trans (by linarith only)
    · have estimate := reciprocalPrimeMass_le_of_theta_crossing leftLarge finite rightHigh.le
        (fun x member => sub_nonneg.mp
          (pilot_theta_signed_to_one_billion (lower.trans member.1) (by norm_num; exact member.2)).1)
        (fun x member => centralAbel_theta_schoenfeld (by norm_num; exact member.1)) finiteLeft
      have crossing := centralAbel_crossingFee_le (coefficient := 2) (by norm_num)
      exact estimate.trans (by linarith only [crossing])
  · have estimate := reciprocalPrimeMass_le_of_schoenfeld leftLarge ordered
      (fun x member => centralAbel_theta_schoenfeld (by norm_num; exact high.le.trans member.1))
    have logBelow := log_le_log (by norm_num : (0 : ℝ) < 1000000000) high.le
    have feeOrder := schoenfeld_reciprocal_charge_antitone (log_nonneg (by norm_num)) logBelow
    have rootExp {x : ℝ} (positive : 0 < x) : exp (-(log x) / 2) = (sqrt x)⁻¹ := by
      rw [show -(log x) / 2 = -(log x / 2) by ring, exp_neg, sqrt_eq_rpow, rpow_def_of_pos positive]
      congr 2
      ring
    rw [rootExp (zero_lt_one.trans leftLarge), rootExp (by norm_num : (0 : ℝ) < 1000000000)] at feeOrder
    simp only [← div_eq_mul_inv, div_div, mul_comm (sqrt left), mul_comm (sqrt (1000000000 : ℝ))] at feeOrder
    have atCrossing := centralAbel_crossingFee_le (coefficient := 3) (by norm_num)
    exact estimate.trans (by linarith only [feeOrder, atCrossing])

theorem centralHarmonicPrefix_wide_defect_ge [GeneralizedRiemannHypothesis] {left : ℝ}
    (lower : 2500000 ≤ left) :
    -(0.00015 : ℝ) ≤ centralHarmonicPrefix left - log (log left) - meisselMertensConstant := by
  have tends := (tendsto_const_nhds (x := centralHarmonicPrefix left - log (log left))).sub
    centralHarmonicPrefix_tendsto
  apply ge_of_tendsto tends
  obtain ⟨n₀, above⟩ := exists_nat_ge left
  filter_upwards [eventually_ge_atTop n₀] with n bound
  have realBelow : (n₀ : ℝ) ≤ n := by exact_mod_cast bound
  have order : left ≤ (n : ℝ) + 1 / 2 := by linarith only [above, realBelow]
  have compared := centralAbel_harmonic_wide_le lower order
  simp only [centralHarmonicPrefix_add_mass order]
  linarith only [compared]

#print axioms centralAbel_harmonic_wide_le
#print axioms centralHarmonicPrefix_wide_defect_ge

end UnifiedSievePilot
