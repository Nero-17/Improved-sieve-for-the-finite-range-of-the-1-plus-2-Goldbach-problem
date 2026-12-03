import RevisedUpperShortLateDiscrepancy
import SprintCentralAbelFiniteContinuation
import OrdinaryDirectedExp

namespace UnifiedSievePilot

open Filter Finset MeasureTheory Real Set ChenSections ChenSections.SectionFour
  ChenSections.MiddleRevised
open scoped Topology
open private centralAbel_finiteBoundary_le centralAbel_log592900_lower
  from SprintCentralAbelFiniteContinuation
open private ChenSections.SectionFour.upperClosedShortDiagonalError_le_of_interval_discrepancy
  from RevisedUpperShortLateDiscrepancy

private theorem centralSwitched_shortFiniteOpen [GeneralizedRiemannHypothesis] {left right : ℝ}
    (lower : 592900 ≤ left) (ordered : left ≤ right) :
    reciprocalPrimeMass left right ≤ log (log right) - log (log left) + 0.000222 := by
  rcases le_or_gt left ((10 : ℝ) ^ 9) with finite | high
  · rcases le_or_gt right ((10 : ℝ) ^ 9) with rightFinite | rightHigh
    · have rootLower : 770 ≤ sqrt left :=
        (le_sqrt (by norm_num) (by linarith only [lower])).mpr (by norm_num; exact lower)
      have logLower := centralAbel_log592900_lower.trans (log_le_log (by norm_num) lower)
      have fee : 2.002 / (sqrt left * log left) ≤ 0.000222 := by
        refine (div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2.002)
          (by norm_num : (0 : ℝ) < 770 * 13.29)
          (mul_le_mul rootLower logLower (by norm_num) (sqrt_nonneg left))).trans ?_
        norm_num
      exact reciprocalPrimeMass_le_of_theta_le_self (by linarith only [lower]) ordered
        (fun x member => by
          have band := (centralAbel_finite_theta (lower.trans member.1)
            (member.2.trans rightFinite)).2
          linarith only [band, sqrt_nonneg x])
        (by simpa only [neg_mul] using (centralAbel_finiteBoundary_le lower finite).trans fee)
    · exact centralAbel_harmonic_continuation_le lower finite rightHigh.le
  · exact (centralAbel_harmonic_wide_le
      ((by norm_num : (2500000 : ℝ) ≤ 10 ^ 9).trans high.le) ordered).trans (by linarith)

private theorem centralSwitched_shortClosed_of_open {threshold left right fee : ℝ}
    (lower : threshold < exp left) (ordered : left ≤ right)
    (leftPositive : 0 < left)
    (opened : ∀ {first last : ℝ}, threshold ≤ first → first ≤ last →
      reciprocalPrimeMass first last ≤ log (log last) - log (log first) + fee) :
    sprintTailSwitchedReciprocalMassClosed (exp left) (exp right) ≤ log right - log left + fee := by
  have continuous : ContinuousAt (fun x : ℝ => log right - log (log x) + fee) (exp left) :=
    (continuousAt_const.sub ((continuousAt_log (by rw [log_exp]; exact leftPositive.ne')).comp
      (continuousAt_log (exp_ne_zero left)))).add continuousAt_const
  have tends := continuous.tendsto.mono_left
    (show 𝓝[<] exp left ≤ 𝓝 (exp left) from nhdsWithin_le_nhds)
  simp only [log_exp] at tends
  apply ge_of_tendsto tends
  filter_upwards [sprintTailSwitched_reciprocalEventuallyEqClosed (exp_pos left) (exp right),
    self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds lower)] with x equal xBelow xAbove
  change x < exp left at xBelow
  change threshold < x at xAbove
  have limit := opened xAbove.le (xBelow.le.trans (exp_le_exp.mpr ordered))
  rwa [equal, log_exp] at limit

/-- The exact closed short column above the finite harmonic-prefix range. -/
theorem centralSwitched_shortColumn_high [GeneralizedRiemannHypothesis] {length radius gate : ℝ}
    (lower : 90 ≤ length) (upper : length ≤ 285) (radiusLe : radius ≤ 1)
    (gateIn : gate ∈ Icc (31 / 96 : ℝ) (65 / 192))
    (cutoff : 592900 < exp (upperShortStart length)) :
    length * upperClosedShortDiagonalError length radius gate ≤ 0.018033 := by
  have positive : 0 < length := by linarith only [lower]
  have startPositive : 0 < upperShortStart length := by unfold upperShortStart upperShortAlpha; positivity
  rcases le_or_gt (exp (upperShortStart length)) (2500000 : ℝ) with medium | high
  · have enclosure := (ordinaryRationalExp_sound (argument := (674 / 45 : ℚ)) (scale := 16)
      (terms := 12) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
    norm_num [ordinaryRationalExp, Finset.sum_range_succ, Nat.factorial] at enclosure
    have anchor : (2500000 : ℝ) < exp (upperShortStart 160) := by
      norm_num [upperShortStart, upperShortAlpha] at enclosure ⊢
      linarith only [enclosure]
    have startLt : upperShortStart length < upperShortStart 160 :=
      exp_lt_exp.mp (medium.trans_lt anchor)
    have lengthLe : length ≤ 160 := by unfold upperShortStart upperShortAlpha at startLt; linarith
    have error := ChenSections.SectionFour.upperClosedShortDiagonalError_le_of_interval_discrepancy
      positive radiusLe gateIn (by norm_num : (0 : ℝ) ≤ 0.000222)
      (fun leftAbove ordered _ => centralSwitched_shortClosed_of_open
        (cutoff.trans_le (exp_le_exp.mpr leftAbove)) ordered (startPositive.trans_le leftAbove)
        centralSwitched_shortFiniteOpen)
    exact (mul_le_mul_of_nonneg_left error positive.le).trans
      (by linarith only [lengthLe])
  · have error := ChenSections.SectionFour.upperClosedShortDiagonalError_le_of_interval_discrepancy
      positive radiusLe gateIn (by norm_num : (0 : ℝ) ≤ 0.00015)
      (fun leftAbove ordered _ => centralSwitched_shortClosed_of_open
        (high.trans_le (exp_le_exp.mpr leftAbove)) ordered (startPositive.trans_le leftAbove)
        centralAbel_harmonic_wide_le)
    exact (mul_le_mul_of_nonneg_left error positive.le).trans
      (by linarith only [upper])

#print axioms centralSwitched_shortColumn_high

end UnifiedSievePilot
