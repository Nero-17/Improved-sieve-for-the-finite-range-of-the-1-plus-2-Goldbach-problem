import SprintCentralSwitchedLongPrice
import SprintTailSwitchedRadialReciprocal
import SprintCentralAbelTheta
import ChenSections.MiddleRevisedReciprocalMonotone

namespace ChenSections.MiddleRevised

open Real Set Filter SectionFour UnifiedSievePilot
open scoped Topology

theorem centralSwitchedSchoenfeldFee_nonneg {cutoff : ℝ} (nonnegative : 0 ≤ cutoff) :
    0 ≤ centralSwitchedSchoenfeldFee cutoff := by
  unfold centralSwitchedSchoenfeldFee
  positivity

/-- Exact signed-Schoenfeld harmonic price on the physical long window. -/
theorem centralSwitched_long_reciprocal_le [GeneralizedRiemannHypothesis] {cutoff left right : ℝ}
    (cutoffLower : 26 ≤ cutoff) (leftAbove : cutoff ≤ left) (ordered : left ≤ right) :
    reciprocalPrimeMass (exp left) (exp right) ≤ log right - log left + centralSwitchedSchoenfeldFee cutoff := by
  have leftThreshold := cutoffLower.trans leftAbove
  have leftPositive : 0 < left := by linarith only [leftThreshold]
  have leftLarge : (10 ^ 9 : ℝ) ≤ exp left :=
    (log_le_iff_le_exp (by norm_num : (0 : ℝ) < 10 ^ 9)).mp
      ((log_le_log (by norm_num : (0 : ℝ) < 10 ^ 9) (by norm_num : (10 ^ 9 : ℝ) ≤ 10 ^ 11)).trans
        (sprintTailPrimeCount_logOneHundredBillion_le.trans leftThreshold))
  have oneLt : 1 < exp left := one_lt_exp_iff.mpr leftPositive
  have actual := reciprocalPrimeMass_le_of_schoenfeld oneLt (exp_le_exp.mpr ordered)
    (fun _ within => centralAbel_theta_schoenfeld (leftLarge.trans within.1))
  have squareRoot : sqrt (exp left) = exp (left / 2) := by
    rw [sqrt_eq_rpow, rpow_def_of_pos (exp_pos _), log_exp]
    congr 1
    ring
  simp only [log_exp, squareRoot] at actual
  have form :
      (3 * left + 6) / (8 * π * exp (left / 2)) = centralSwitchedSchoenfeldFee left := by
    unfold centralSwitchedSchoenfeldFee
    rw [show -left / 2 = -(left / 2) by ring, exp_neg]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  rw [form] at actual
  exact actual.trans (add_le_add le_rfl
    (schoenfeld_reciprocal_charge_antitone (by linarith only [cutoffLower]) leftAbove))

theorem centralSwitched_long_reciprocalClosed_le [GeneralizedRiemannHypothesis] {cutoff left right : ℝ}
    (cutoffLower : 26 ≤ cutoff) (leftAbove : cutoff < left) (ordered : left ≤ right) :
    sprintTailSwitchedReciprocalMassClosed (exp left) (exp right) ≤
      log right - log left + centralSwitchedSchoenfeldFee cutoff := by
  have leftPositive : 0 < left := by linarith only [cutoffLower, leftAbove]
  have expBelow := exp_lt_exp.mpr leftAbove
  have continuous : ContinuousAt (fun x : ℝ =>
      log right - log (log x) + centralSwitchedSchoenfeldFee cutoff) (exp left) :=
    (continuousAt_const.sub ((continuousAt_log (by rw [log_exp]; exact leftPositive.ne')).comp
      (continuousAt_log (exp_ne_zero left)))).add continuousAt_const
  have tends := continuous.tendsto.mono_left
    (show 𝓝[<] exp left ≤ 𝓝 (exp left) from nhdsWithin_le_nhds)
  simp only [log_exp] at tends
  apply ge_of_tendsto tends
  filter_upwards [sprintTailSwitched_reciprocalEventuallyEqClosed (exp_pos left) (exp right),
    self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds expBelow)] with x equal xBelow xAbove
  change x < exp left at xBelow
  change exp cutoff < x at xAbove
  have xPositive := (exp_pos cutoff).trans xAbove
  have above : cutoff ≤ log x := (le_log_iff_exp_le xPositive).mpr xAbove.le
  have xRight : log x ≤ right := (log_le_iff_le_exp xPositive).mpr
    (xBelow.le.trans (exp_le_exp.mpr ordered))
  have bound := centralSwitched_long_reciprocal_le cutoffLower above xRight
  rwa [exp_log xPositive, equal] at bound

#print axioms centralSwitched_long_reciprocal_le
#print axioms centralSwitched_long_reciprocalClosed_le

end ChenSections.MiddleRevised
