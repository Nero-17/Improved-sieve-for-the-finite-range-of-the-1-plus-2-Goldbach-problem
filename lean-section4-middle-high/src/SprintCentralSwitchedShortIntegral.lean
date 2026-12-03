import SprintCentralSwitchedShortPrefix

namespace UnifiedSievePilot

open Filter Real Set MeasureTheory ChenSections ChenSections.SectionFour
open private ChenSections.SectionFour.upperShort_integral_le_majorant
  from SprintCentralSwitchedShortAbel

noncomputable section

private theorem centralSwitched_logRosserAnchor :
    (14.73 : ℝ) ≤ log 2511434 ∧ log (2511434 : ℝ) ≤ 14.74 := by
  have lower := (ordinaryRationalExp_sound (argument := (14.73 : ℚ)) (scale := 16)
    (terms := 12) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2
  have upper := (ordinaryRationalExp_sound (argument := (14.74 : ℚ)) (scale := 16)
    (terms := 12) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
  norm_num [ordinaryRationalExp, Finset.sum_range_succ, Nat.factorial] at lower upper
  exact ⟨(le_log_iff_exp_le (by norm_num)).mpr (by linarith only [lower]),
    (log_le_iff_le_exp (by norm_num)).mpr (by linarith only [upper])⟩

private theorem centralSwitched_expEarlyEnd :
    exp (-(14.74 : ℝ) / 2) ≥ 1 / 1590 := by
  have enclosure := (ordinaryRationalExp_sound (argument := (7.37 : ℚ)) (scale := 8)
    (terms := 12) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2
  norm_num [ordinaryRationalExp, Finset.sum_range_succ, Nat.factorial] at enclosure
  rw [show -(14.74 : ℝ) / 2 = -7.37 by norm_num, exp_neg, ← one_div]
  exact div_le_div_of_nonneg_left (by norm_num) (exp_pos _) (by linarith only [enclosure])

private theorem centralSwitched_shortEarlyIntegral {base lower upper expLower : ℝ}
    (basePositive : 0 < base) (baseUpper : base ≤ 13.3) (below : base ≤ lower)
    (ordered : lower ≤ upper) (top : upper ≤ 14.74)
    (expLowerPositive : 0 < expLower) (expBound : expLower ≤ exp (base / 2)) :
    (∫ u in lower..upper, max 0 (2 * exp (-u / 2) / base - 0.000058)) ≤
      (4 / base) * (1 / expLower - 1 / 1590) - 0.000058 * (14.74 - base) := by
  let integrand (u : ℝ) := 2 * exp (-u / 2) / base - 0.000058
  have nonnegative (u : ℝ) (atMost : u ≤ 14.74) : 0 ≤ integrand u := by
    unfold integrand
    have expLower := centralSwitched_expEarlyEnd.trans
      (exp_le_exp.mpr (by linarith only [atMost] : -(14.74 : ℝ) / 2 ≤ -u / 2))
    apply sub_nonneg.mpr
    apply (le_div_iff₀ basePositive).mpr
    linarith only [expLower, baseUpper]
  have continuous : Continuous integrand := by unfold integrand; fun_prop
  have monotone := intervalIntegral.integral_mono_interval (μ := volume) below ordered top
    (Eventually.of_forall (fun u : ℝ => show 0 ≤ max 0 (integrand u) from le_max_left _ _))
    ((continuous_const.max continuous).intervalIntegrable base 14.74)
  change (∫ u in lower..upper, max 0 (integrand u)) ≤ _
  refine monotone.trans ?_
  have equal : (∫ u in base..(14.74 : ℝ), max 0 (integrand u)) =
      ∫ u in base..(14.74 : ℝ), integrand u := by
    refine intervalIntegral.integral_congr (fun u inside => max_eq_right (nonnegative u ?_))
    exact ((uIcc_of_le (by linarith only [baseUpper] : base ≤ 14.74)) ▸ inside).2
  rw [equal]
  have derivative (u : ℝ) :
      HasDerivAt (fun t => -(4 / base) * exp (-t / 2) - 0.000058 * t) (integrand u) u := by
    have linear := ((hasDerivAt_id' u).neg).div_const (2 : ℝ)
    have exponential := (Real.hasDerivAt_exp (-u / 2)).comp u linear
    convert ((exponential.const_mul (-(4 / base))).sub ((hasDerivAt_id' u).const_mul 0.000058))
      using 1 <;> first
      | (funext t; dsimp [Function.comp_apply])
      | (dsimp [integrand, Function.comp_apply] <;> ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (by linarith only [baseUpper] : base ≤ 14.74) (by fun_prop)
    (fun u _ => derivative u) (continuous.intervalIntegrable _ _)]
  have atBase : exp (-base / 2) ≤ 1 / expLower := by
    rw [show -base / 2 = -(base / 2) by ring, exp_neg, ← one_div]
    exact div_le_div_of_nonneg_left (by norm_num) expLowerPositive expBound
  have compared := mul_le_mul_of_nonneg_left (sub_le_sub atBase centralSwitched_expEarlyEnd)
    (show 0 ≤ 4 / base by positivity)
  linarith only [compared]

/-- The early closed short column uses an exact signed integral with separate
finite Rosser, finite continuation, and high Schoenfeld ranges. -/
theorem centralSwitched_shortIntegral_le [GeneralizedRiemannHypothesis]
    {length radius gate base expLower : ℝ}
    (lengthPositive : 0 < length) (gateLower : upperShortLongGate ≤ gate) (radiusLe : radius ≤ 1)
    (support : upperShortAlpha + 2 * gate ≤ radius)
    (shortLarge : 4500 ≤ exp (upperShortStart length))
    (shortSmall : exp (upperShortStart length) ≤ 592900)
    (basePositive : 0 < base) (baseUpper : base ≤ 13.3)
    (below : base ≤ upperShortStart length)
    (expLowerPositive : 0 < expLower) (expBound : expLower ≤ exp (base / 2)) :
    length * (∫ u in upperShortStart length..upperShortFinish length radius gate,
      upperShortDiagonalSlope length radius gate u * upperShortLogDefect 0.26157 u) ≤
      (1 / (4 * upperShortLongGate ^ 2)) *
        ((4 / base) * (1 / expLower - 1 / 1590) - 0.000058 * (14.74 - base) + 0.00098034) := by
  let lower := upperShortStart length
  let upper := upperShortFinish length radius gate
  let anchor := log (2511434 : ℝ)
  let first := min upper anchor
  let second := min upper 21
  let third := min upper 24
  let slope := upperShortDiagonalSlope length radius gate
  let cap := 1 / (4 * upperShortLongGate ^ 2 * length)
  have ordered : lower ≤ upper := by
    unfold lower upper upperShortStart upperShortFinish
    rw [mul_comm upperShortAlpha]
    exact mul_le_mul_of_nonneg_left (by linarith only [support]) lengthPositive.le
  have lowerAnchor : lower ≤ anchor :=
    (le_log_iff_exp_le (by norm_num)).mpr (shortSmall.trans (by norm_num))
  have anchorBounds : (14.73 : ℝ) ≤ anchor ∧ anchor ≤ 14.74 := centralSwitched_logRosserAnchor
  have lowerFirst : lower ≤ first := le_min ordered lowerAnchor
  have firstSecond : first ≤ second := min_le_min_left _ (by linarith only [anchorBounds.2])
  have secondThird : second ≤ third := min_le_min_left _ (by norm_num)
  have thirdUpper : third ≤ upper := min_le_left _ _
  have lowerPositive : 0 < lower := basePositive.trans_le below
  have capNonnegative : 0 ≤ cap := by unfold cap; positivity
  have contiguous {left right : ℝ} (atLeft : lower ≤ left) (atRight : right ≤ upper) :
      Icc left right ⊆ Icc lower upper :=
    fun _ member => ⟨atLeft.trans member.1, member.2.trans atRight⟩
  have continuous := upperShortDiagonalSlope_continuousOn lengthPositive gateLower radiusLe
  have bound := fun u member =>
    upperShortDiagonalSlope_bounds (u := u) lengthPositive gateLower radiusLe member
  have compare {left right : ℝ} (atLeft : lower ≤ left) (atRight : right ≤ upper)
      (order : left ≤ right) (majorant : ℝ → ℝ) (smooth : Continuous majorant)
      (nonnegative : ∀ u ∈ Icc left right, 0 ≤ majorant u)
      (upperDefect : ∀ u ∈ Icc left right, upperShortLogDefect 0.26157 u ≤ majorant u) :
      (∫ u in left..right, slope u * upperShortLogDefect 0.26157 u) ≤ cap *
        ∫ u in left..right, majorant u :=
    ChenSections.SectionFour.upperShort_integral_le_majorant (lowerPositive.trans_le atLeft) order
      (continuous.mono (contiguous atLeft atRight)) smooth.continuousOn
      (fun u member => bound u (contiguous atLeft atRight member)) nonnegative upperDefect
  let early (u : ℝ) := max 0 (2 * exp (-u / 2) / base - 0.000058)
  have earlyBound := compare le_rfl (min_le_left _ _) lowerFirst early (by unfold early; fun_prop)
    (fun _ _ => le_max_left _ _) (by
      intro u member
      have fromBase := below.trans member.1
      have atLeast := shortLarge.trans (exp_le_exp.mpr member.1)
      have atMost : exp u ≤ (2511434 : ℝ) := by
        have ub := exp_le_exp.mpr (member.2.trans (min_le_right upper anchor))
        rwa [show exp anchor = (2511434 : ℝ) by unfold anchor; rw [exp_log (by norm_num)]] at ub
      have defect := centralSwitched_shortDefect_early atLeast atMost
      have reciprocal := div_le_div_of_nonneg_left (show 0 ≤ 2 * exp (-u / 2) by positivity)
        basePositive fromBase
      exact defect.trans ((sub_le_sub_right reciprocal _).trans (le_max_right _ _)))
  have earlyArea := centralSwitched_shortEarlyIntegral basePositive baseUpper below lowerFirst
    ((min_le_right upper anchor).trans anchorBounds.2) expLowerPositive expBound
  have rising {u : ℝ} (fromFirst : first ≤ u) (inSecond : u ≤ second) :
      u = upper ∨ anchor ≤ u := by
    rcases le_or_gt upper anchor with endsEarly | afterAnchor
    · left
      exact le_antisymm (inSecond.trans (min_le_left _ _)) (by simpa only [first, min_eq_left endsEarly] using fromFirst)
    · right
      simpa only [first, min_eq_right afterAnchor.le] using fromFirst
  have constantCompare {left right fee : ℝ} (atLeft : lower ≤ left) (atRight : right ≤ upper)
      (order : left ≤ right) (feeNonnegative : 0 ≤ fee)
      (upperDefect : ∀ u ∈ Ioo left right, upperShortLogDefect 0.26157 u ≤ fee) :
      (∫ u in left..right, slope u * upperShortLogDefect 0.26157 u) ≤ cap * (fee * (right - left)) := by
    have asIntegral : (∫ _ in left..right, cap * fee) = cap * (fee * (right - left)) := by
      rw [intervalIntegral.integral_const]
      simp only [smul_eq_mul]
      ring
    rw [← asIntegral]
    apply intervalIntegral.integral_mono_on_of_le_Ioo order
    · exact upperShortLogDefect_mul_integrable (lowerPositive.trans_le atLeft) order
        (continuous.mono (contiguous atLeft atRight))
    · exact intervalIntegrable_const
    · intro u member
      have pointwise := bound u (contiguous atLeft atRight ⟨member.1.le, member.2.le⟩)
      exact (mul_le_mul_of_nonneg_left (upperDefect u member) pointwise.1).trans
        (mul_le_mul_of_nonneg_right pointwise.2 feeNonnegative)
  have middleIntegral := constantCompare lowerFirst (min_le_left _ _) firstSecond
    (show 0 ≤ (0.000142 : ℝ) by norm_num) (by
      intro u member
      rcases rising member.1.le member.2.le with atEnd | fromAnchor
      · exact ((not_lt_of_ge ((min_le_left upper (21 : ℝ)))) (atEnd ▸ member.2)).elim
      · apply centralSwitched_shortDefect_medium
        exact (log_le_iff_le_exp (by norm_num)).mp fromAnchor)
  have highIntegral := constantCompare (lowerFirst.trans firstSecond) (min_le_left _ _) secondThird
    (show 0 ≤ (0.00003 : ℝ) by norm_num) (by
      intro u member
      apply centralSwitched_shortDefect_upper21
      rcases le_or_gt upper 21 with earlier | later
      · have contradiction : upper < u := by simpa only [second, min_eq_left earlier] using member.1
        exact (not_lt_of_ge (member.2.le.trans (min_le_left _ _)) contradiction).elim
      · simpa only [second, min_eq_right later.le] using member.1.le)
  have topIntegral := constantCompare (lowerFirst.trans (firstSecond.trans secondThird)) le_rfl thirdUpper
    (show 0 ≤ (0 : ℝ) by norm_num) (by
      intro u member
      apply centralSwitched_shortDefect_upper24
      rcases le_or_gt upper 24 with earlier | later
      · have contradiction : upper < u := by simpa only [third, min_eq_left earlier] using member.1
        exact (not_lt_of_ge member.2.le contradiction).elim
      · simpa only [third, min_eq_right later.le] using member.1.le)
  have middleWidth : second - first ≤ 21 - 14.73 := by
    rcases le_or_gt upper anchor with earlyEnd | lateEnd
    · have : second ≤ upper := min_le_left _ _
      simp only [first, min_eq_left earlyEnd]
      linarith only [this]
    · have : second ≤ (21 : ℝ) := min_le_right _ _
      simp only [first, min_eq_right lateEnd.le]
      linarith only [this, anchorBounds.1]
  have highWidth : third - second ≤ 24 - 21 := by
    rcases le_or_gt upper 21 with earlyEnd | lateEnd
    · have : third ≤ upper := min_le_left _ _
      simp only [second, min_eq_left earlyEnd]
      linarith only [this]
    · have : third ≤ (24 : ℝ) := min_le_right _ _
      simp only [second, min_eq_right lateEnd.le]
      linarith only [this]
  have integrable {left right : ℝ} (atLeft : lower ≤ left) (atRight : right ≤ upper)
      (order : left ≤ right) :
      IntervalIntegrable (fun u => slope u * upperShortLogDefect 0.26157 u) volume left right :=
    upperShortLogDefect_mul_integrable (lowerPositive.trans_le atLeft) order
      (continuous.mono (contiguous atLeft atRight))
  have intFirst := integrable le_rfl (min_le_left _ _) lowerFirst
  have intSecond := integrable lowerFirst (min_le_left _ _) firstSecond
  have intThird := integrable (lowerFirst.trans firstSecond) (min_le_left _ _) secondThird
  have intFourth := integrable (lowerFirst.trans (firstSecond.trans secondThird)) le_rfl thirdUpper
  have splitFirst := intervalIntegral.integral_add_adjacent_intervals intFirst intSecond
  have splitSecond := intervalIntegral.integral_add_adjacent_intervals (intFirst.trans intSecond) intThird
  have splitThird := intervalIntegral.integral_add_adjacent_intervals
    ((intFirst.trans intSecond).trans intThird) intFourth
  have comparison : (∫ u in lower..upper, slope u * upperShortLogDefect 0.26157 u) ≤ cap *
      ((4 / base) * (1 / expLower - 1 / 1590) - 0.000058 * (14.74 - base) + 0.00098034) := by
    have firstBound := earlyBound.trans (mul_le_mul_of_nonneg_left earlyArea capNonnegative)
    have secondBound := middleIntegral.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left middleWidth (by norm_num : (0 : ℝ) ≤ 0.000142)) capNonnegative)
    have thirdBound := highIntegral.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left highWidth (by norm_num : (0 : ℝ) ≤ 0.00003)) capNonnegative)
    simp only [zero_mul, mul_zero] at topIntegral
    linarith only [splitFirst, splitSecond, splitThird, firstBound, secondBound, thirdBound, topIntegral]
  have factor : length * cap = 1 / (4 * upperShortLongGate ^ 2) := by
    unfold cap
    field_simp [lengthPositive.ne', show upperShortLongGate ≠ 0 by norm_num [upperShortLongGate]]
  convert mul_le_mul_of_nonneg_left comparison lengthPositive.le using 1
  rw [← mul_assoc, factor]

end

end UnifiedSievePilot
