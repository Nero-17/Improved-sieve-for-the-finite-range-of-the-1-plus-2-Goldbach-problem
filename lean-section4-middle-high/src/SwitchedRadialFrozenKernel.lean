import SwitchedRadialJumpPayment
import SwitchedRadialLongTransform
import SieveScore
import Mathlib.MeasureTheory.Integral.Prod

namespace UnifiedSievePilot

open Real Set MeasureTheory

noncomputable section

private def switchedRadialGateMeasure : Measure ℝ :=
  volume.restrict (Icc (31 / 96) (65 / 192))

private instance : IsFiniteMeasure switchedRadialGateMeasure := by
  unfold switchedRadialGateMeasure
  exact isFiniteMeasure_restrict.mpr (by simp)

private def switchedRadialTimeMeasure : Measure ℝ := volume.restrict (Icc 0 47)

private instance : IsFiniteMeasure switchedRadialTimeMeasure := by
  unfold switchedRadialTimeMeasure
  exact isFiniteMeasure_restrict.mpr (by simp)

private abbrev switchedRadialBox := ℝ × (ℝ × ℝ)

private def switchedRadialBoxMeasure : Measure switchedRadialBox :=
  switchedRadialTimeMeasure.prod (switchedRadialGateMeasure.prod switchedRadialGateMeasure)

private instance : IsFiniteMeasure switchedRadialBoxMeasure := by
  unfold switchedRadialBoxMeasure
  infer_instance

private theorem switchedRadialBox_support :
    ∀ᵐ z ∂switchedRadialBoxMeasure,
      z ∈ Icc (0 : ℝ) 47 ×ˢ (Icc (31 / 96) (65 / 192) ×ˢ Icc (31 / 96) (65 / 192)) := by
  unfold switchedRadialBoxMeasure switchedRadialTimeMeasure switchedRadialGateMeasure
  simp only [Measure.prod_restrict]
  exact ae_restrict_mem (measurableSet_Icc.prod (measurableSet_Icc.prod measurableSet_Icc))

private def switchedRadialTotal (length short time : ℝ) :=
  min (31 / 32 : ℝ) (1 - (short + time) / length)

private def switchedRadialBoxIntegrand (length short : ℝ) (z : switchedRadialBox) :=
  switchedRadialQuartic length z.1 *
    switchedLongGateDensity (switchedRadialTotal length short z.1) z.2.1 z.2.2

def switchedRadialShortMark (length short : ℝ) : ℝ :=
  1 - longColumnLowerRamp (31 / 96) (65 / 192) (short / length) / 3

def switchedRadialFrozenKernel (length short : ℝ) : ℝ :=
  ((3 / 2 : ℝ) / ((65 / 192 : ℝ) - 31 / 96) ^ 2) *
    switchedRadialShortMark length short *
    ∫ z, switchedRadialBoxIntegrand length short z ∂switchedRadialBoxMeasure

theorem switchedRadialShortMark_nonneg (length short : ℝ) :
    0 ≤ switchedRadialShortMark length short := by
  unfold switchedRadialShortMark longColumnLowerRamp
  have := min_le_left (1 : ℝ) (max 0 ((short / length - 31 / 96) / (65 / 192 - 31 / 96)))
  linarith

private theorem switchedRadialShortMark_antitone {length u₁ u₂ : ℝ}
    (positive : 0 < length) (ordered : u₁ ≤ u₂) :
    switchedRadialShortMark length u₂ ≤ switchedRadialShortMark length u₁ := by
  unfold switchedRadialShortMark longColumnLowerRamp
  have fraction := div_le_div_of_nonneg_right ordered positive.le
  have ramp :
      min 1 (max 0 ((u₁ / length - 31 / 96) / (65 / 192 - 31 / 96))) ≤
        min 1 (max 0 ((u₂ / length - 31 / 96) / (65 / 192 - 31 / 96))) :=
    min_le_min le_rfl (max_le_max le_rfl
      (div_le_div_of_nonneg_right (sub_le_sub_right fraction (31 / 96 : ℝ)) (by norm_num)))
  linarith

private theorem switchedRadialLongDensity_le_four {total first second : ℝ}
    (firstLower : 31 / 96 ≤ first) (secondLower : 31 / 96 ≤ second)
    (upper : total ≤ 31 / 32) :
    switchedLongGateDensity total first second ≤ 4 := by
  unfold switchedLongGateDensity
  split
  · rename_i support
    have totalPos : 0 < total := by linarith
    have firstPositive : 0 < first := by linarith
    have secondPositive : 0 < second := by linarith
    have firstRatioPositive : 0 < (total - first) / second := div_pos (by linarith) secondPositive
    have secondRatioPositive : 0 < (total - second) / first := div_pos (by linarith) firstPositive
    have firstRatioBound : (total - first) / second ≤ 2 :=
      (div_le_iff₀ secondPositive).mpr (by linarith)
    have secondRatioBound : (total - second) / first ≤ 2 :=
      (div_le_iff₀ firstPositive).mpr (by linarith)
    have firstLog := log_le_sub_one_of_pos firstRatioPositive
    have secondLog := log_le_sub_one_of_pos secondRatioPositive
    rw [mul_comm first second, ← div_mul_div_comm, log_mul firstRatioPositive.ne' secondRatioPositive.ne']
    apply (div_le_iff₀ totalPos).mpr
    linarith
  · norm_num

private theorem switchedRadialQuartic_bounds {length time : ℝ}
    (lengthLower : (25 / 12 : ℝ) ≤ length) (timeNonnegative : 0 ≤ time) :
    switchedRadialQuartic length time ∈ Icc 0 1 := by
  have lengthPositive : 0 < length := by linarith
  have baseNonnegative : 0 ≤ switchedRadialBase time :=
    sub_nonneg.mpr (exp_le_exp.mpr (by linarith))
  have factorNonnegative : 0 ≤ 1 - (25 / 12 : ℝ) / length :=
    sub_nonneg.mpr ((div_le_one lengthPositive).mpr lengthLower)
  refine ⟨(mul_nonneg factorNonnegative baseNonnegative).trans
    (switchedRadialQuartic_lower lengthPositive timeNonnegative), ?_⟩
  have baseUpper : switchedRadialBase time ≤ 1 := by
    unfold switchedRadialBase
    exact (sub_le_self _ (exp_pos _).le).trans ((exp_le_one_iff).mpr (by linarith))
  unfold switchedRadialQuartic
  have factorUpper : 1 -
      (exp (-time) + exp (-2 * time) / 2 + exp (-3 * time) / 3 + exp (-4 * time) / 4) /
        length ≤ 1 := sub_le_self _ (by positivity)
  exact (mul_le_of_le_one_right baseNonnegative factorUpper).trans baseUpper

private theorem switchedRadialBoxIntegrand_bounds {length short : ℝ} (lengthLower : 25 / 12 ≤ length) :
    ∀ᵐ z ∂switchedRadialBoxMeasure, switchedRadialBoxIntegrand length short z ∈ Icc 0 4 := by
  filter_upwards [switchedRadialBox_support] with z member
  change z.1 ∈ Icc (0 : ℝ) 47 ∧ (z.2.1 ∈ Icc (31 / 96 : ℝ) (65 / 192) ∧
    z.2.2 ∈ Icc (31 / 96 : ℝ) (65 / 192)) at member
  have quartic := switchedRadialQuartic_bounds lengthLower member.1.1
  have densityPos := switchedLongGateDensity_nonnegative (total := switchedRadialTotal length short z.1)
    (by linarith [member.2.1.1] : (0 : ℝ) < z.2.1) (by linarith [member.2.2.1] : (0 : ℝ) < z.2.2)
  have densityCap := switchedRadialLongDensity_le_four
    (total := switchedRadialTotal length short z.1) member.2.1.1 member.2.2.1
    (min_le_left (31 / 32 : ℝ) (1 - (short + z.1) / length))
  unfold switchedRadialBoxIntegrand
  exact ⟨mul_nonneg quartic.1 densityPos, (mul_le_mul_of_nonneg_right quartic.2 densityPos).trans
    (by simpa using densityCap)⟩

private theorem switchedRadialBoxIntegrand_measurable (length short : ℝ) :
    Measurable (switchedRadialBoxIntegrand length short) := by
  unfold switchedRadialBoxIntegrand
  have quartic : Measurable (fun z : switchedRadialBox => switchedRadialQuartic length z.1) := by
    unfold switchedRadialQuartic switchedRadialBase
    fun_prop
  refine quartic.mul ?_
  unfold switchedLongGateDensity
  have total : Measurable (fun z : switchedRadialBox => switchedRadialTotal length short z.1) := by
    unfold switchedRadialTotal
    fun_prop
  have first : Measurable (fun z : switchedRadialBox => z.2.1) := by fun_prop
  have second : Measurable (fun z : switchedRadialBox => z.2.2) := by fun_prop
  exact Measurable.ite (measurableSet_lt (first.add second) total) (by fun_prop) measurable_const

private theorem switchedRadialBoxIntegrand_integrable {length : ℝ} (lengthLower : 25 / 12 ≤ length) (short : ℝ) :
    Integrable (switchedRadialBoxIntegrand length short) switchedRadialBoxMeasure :=
  Integrable.of_mem_Icc 0 4 (switchedRadialBoxIntegrand_measurable length short).aemeasurable
    (switchedRadialBoxIntegrand_bounds lengthLower)

theorem switchedRadialFrozenKernel_continuous {length : ℝ} (lengthLower : 25 / 12 ≤ length) :
    Continuous (switchedRadialFrozenKernel length) := by
  have inner : Continuous (fun short => ∫ z, switchedRadialBoxIntegrand length short z
      ∂switchedRadialBoxMeasure) := by
    apply continuous_of_dominated (bound := fun _ => 4)
      (fun short => (switchedRadialBoxIntegrand_measurable length short).aestronglyMeasurable)
    · intro short
      filter_upwards [switchedRadialBoxIntegrand_bounds (short := short) lengthLower] with z bound
      simpa [Real.norm_eq_abs, abs_of_nonneg bound.1] using bound.2
    · exact integrable_const _
    · filter_upwards [switchedRadialBox_support] with z member
      have left : (0 : ℝ) < z.2.1 := by linarith [member.2.1.1]
      have right : (0 : ℝ) < z.2.2 := by linarith [member.2.2.1]
      have density := switchedLongGateDensity_continuous left right
      unfold switchedRadialBoxIntegrand switchedRadialTotal
      exact continuous_const.mul (density.comp (by fun_prop))
  unfold switchedRadialFrozenKernel switchedRadialShortMark longColumnLowerRamp
  fun_prop

theorem switchedRadialFrozenKernel_nonnegative {length : ℝ} (lengthLower : 25 / 12 ≤ length)
    (short : ℝ) : 0 ≤ switchedRadialFrozenKernel length short := by
  unfold switchedRadialFrozenKernel
  apply mul_nonneg (mul_nonneg (by norm_num) (switchedRadialShortMark_nonneg _ _))
  exact integral_nonneg_of_ae (Filter.Eventually.mono (switchedRadialBoxIntegrand_bounds lengthLower)
    fun _ bound => bound.1)

/-- The true frozen radial kernel decreases with the short logarithm, as
required by the comparison with the signed Abel envelope. -/
theorem switchedRadialFrozenKernel_antitone {length : ℝ} (lengthLower : 25 / 12 ≤ length) :
    Antitone (switchedRadialFrozenKernel length) := by
  intro first second ordered
  have lengthPositive : 0 < length := by linarith
  have frozenOrder : (∫ z, switchedRadialBoxIntegrand length second z ∂switchedRadialBoxMeasure) ≤
      ∫ z, switchedRadialBoxIntegrand length first z ∂switchedRadialBoxMeasure := by
    apply integral_mono_ae (switchedRadialBoxIntegrand_integrable lengthLower second)
      (switchedRadialBoxIntegrand_integrable lengthLower first)
    filter_upwards [switchedRadialBox_support] with z member
    have totalOrder : switchedRadialTotal length second z.1 ≤ switchedRadialTotal length first z.1 := by
      unfold switchedRadialTotal
      exact min_le_min le_rfl (sub_le_sub_left
        (div_le_div_of_nonneg_right (add_le_add ordered (le_rfl : z.1 ≤ z.1)) lengthPositive.le) _)
    apply mul_le_mul_of_nonneg_left
      (switchedLongGateDensity_mono_total_through member.2.1.1 member.2.2.1 totalOrder (min_le_left _ _))
    exact (switchedRadialQuartic_bounds lengthLower member.1.1).1
  have firstNonneg : 0 ≤ ∫ z, switchedRadialBoxIntegrand length first z ∂switchedRadialBoxMeasure :=
    integral_nonneg_of_ae (Filter.Eventually.mono (switchedRadialBoxIntegrand_bounds lengthLower)
      fun _ bound => bound.1)
  unfold switchedRadialFrozenKernel
  calc
    _ ≤ ((3 / 2 : ℝ) / ((65 / 192 : ℝ) - 31 / 96) ^ 2) *
        switchedRadialShortMark length second *
          ∫ z, switchedRadialBoxIntegrand length first z ∂switchedRadialBoxMeasure :=
      mul_le_mul_of_nonneg_left frozenOrder (mul_nonneg (by norm_num) (switchedRadialShortMark_nonneg _ _))
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (switchedRadialShortMark_antitone lengthPositive ordered) (by norm_num)) firstNonneg

private theorem switchedRadialQuartic_mono_length {first second v : ℝ}
    (positive : 0 < first) (ordered : first ≤ second) (nonnegative : 0 ≤ v) :
    switchedRadialQuartic first v ≤ switchedRadialQuartic second v := by
  have basePositive : 0 ≤ switchedRadialBase v :=
    sub_nonneg.mpr (exp_le_exp.mpr (by linarith))
  unfold switchedRadialQuartic
  apply mul_le_mul_of_nonneg_left _ basePositive
  exact sub_le_sub_left (div_le_div_of_nonneg_left (by positivity) positive ordered) _

private theorem switchedRadialShortMark_mono_length {first second short : ℝ}
    (positive : 0 < first) (ordered : first ≤ second) (shortNonnegative : 0 ≤ short) :
    switchedRadialShortMark first short ≤ switchedRadialShortMark second short := by
  unfold switchedRadialShortMark longColumnLowerRamp
  have fraction := div_le_div_of_nonneg_left shortNonnegative positive ordered
  have ramp :
      min 1 (max 0 ((short / second - 31 / 96) / (65 / 192 - 31 / 96))) ≤
        min 1 (max 0 ((short / first - 31 / 96) / (65 / 192 - 31 / 96))) :=
    min_le_min le_rfl (max_le_max le_rfl
      (div_le_div_of_nonneg_right (sub_le_sub_right fraction (31 / 96 : ℝ)) (by norm_num)))
  linarith only [ramp]

/-- Freezing the logarithmic length at its right endpoint increases the
physical radial kernel, with the short logarithm held fixed. -/
theorem switchedRadialFrozenKernel_mono_length {first second short : ℝ}
    (lengthLower : 25 / 12 ≤ first) (ordered : first ≤ second) (shortNonnegative : 0 ≤ short) :
    switchedRadialFrozenKernel first short ≤ switchedRadialFrozenKernel second short := by
  have firstPositive : 0 < first := by linarith
  have secondLower := lengthLower.trans ordered
  have innerOrder :
      (∫ z, switchedRadialBoxIntegrand first short z ∂switchedRadialBoxMeasure) ≤
        (∫ z, switchedRadialBoxIntegrand second short z ∂switchedRadialBoxMeasure) := by
    apply integral_mono_ae (switchedRadialBoxIntegrand_integrable lengthLower short)
      (switchedRadialBoxIntegrand_integrable secondLower short)
    filter_upwards [switchedRadialBox_support] with z member
    have timeNonnegative : 0 ≤ z.1 := member.1.1
    have totalOrder : switchedRadialTotal first short z.1 ≤ switchedRadialTotal second short z.1 := by
      unfold switchedRadialTotal
      exact min_le_min le_rfl
        (sub_le_sub_left (div_le_div_of_nonneg_left
          (add_nonneg shortNonnegative timeNonnegative) firstPositive ordered) _)
    have densityOrder := switchedLongGateDensity_mono_total_through
      member.2.1.1 member.2.2.1 totalOrder (min_le_left _ _)
    have densityNonnegative := switchedLongGateDensity_nonnegative
      (total := switchedRadialTotal first short z.1)
      (by linarith [member.2.1.1] : (0 : ℝ) < z.2.1) (by linarith [member.2.2.1] : (0 : ℝ) < z.2.2)
    exact mul_le_mul (switchedRadialQuartic_mono_length firstPositive ordered timeNonnegative)
      densityOrder densityNonnegative (switchedRadialQuartic_bounds secondLower timeNonnegative).1
  have firstInner : 0 ≤ ∫ z, switchedRadialBoxIntegrand first short z ∂switchedRadialBoxMeasure :=
    integral_nonneg_of_ae (Filter.Eventually.mono (switchedRadialBoxIntegrand_bounds lengthLower)
      fun _ bound => bound.1)
  have secondMark := switchedRadialShortMark_nonneg second short
  have coefficient : 0 ≤ ((3 / 2 : ℝ) / ((65 / 192 : ℝ) - 31 / 96) ^ 2) := by norm_num
  unfold switchedRadialFrozenKernel
  exact mul_le_mul
    (mul_le_mul_of_nonneg_left (switchedRadialShortMark_mono_length firstPositive ordered shortNonnegative)
      coefficient) innerOrder firstInner (mul_nonneg coefficient secondMark)

theorem switchedRadialTotal_eq_pilot {length short time : ℝ}
    (lengthLower : 46.43 ≤ length) (lengthUpper : length ≤ 46.67)
    (shortLower : (3 / 32 : ℝ) * 46.43 ≤ short) (timeNonnegative : 0 ≤ time) :
    switchedRadialTotal length short time = 1 - (short + time) / length := by
  have positive : 0 < length := by linarith only [lengthLower]
  have small : length / 32 ≤ short + time := by norm_num at *; linarith only [lengthUpper, shortLower, timeNonnegative]
  unfold switchedRadialTotal
  apply min_eq_right
  have lower : (1 / 32 : ℝ) ≤ (short + time) / length := (le_div_iff₀ positive).mpr (by
    calc
      _ = length / 32 := by ring
      _ ≤ _ := small)
  linarith only [lower]

/-- Average of the continuous long columns over the two normalized gate
coordinates. The physical gates in each summand are scaled by length. -/
def switchedRadialLongGateMean (length center cap : ℝ) : ℝ :=
  (∫ gates : ℝ × ℝ, switchedLongContinuousColumns length center
      (gates.1 * length) cap (gates.2 * length) cap
    ∂switchedRadialGateMeasure.prod switchedRadialGateMeasure) /
      ((65 / 192 : ℝ) - 31 / 96) ^ 2

private theorem switchedRadialInner_eq_longColumns {length short cap first second : ℝ}
    (lengthLower : 46.43 ≤ length) (lengthUpper : length ≤ 46.67)
    (shortLower : (3 / 32 : ℝ) * 46.43 ≤ short)
    (capBound : (65 / 192 : ℝ) * length ≤ cap)
    (cover : length - short ≤ cap + (31 / 96 : ℝ) * length)
    (firstWithin : first ∈ Icc (31 / 96 : ℝ) (65 / 192))
    (secondWithin : second ∈ Icc (31 / 96 : ℝ) (65 / 192)) :
    (∫ v, switchedRadialBoxIntegrand length short (v, first, second) ∂switchedRadialTimeMeasure) =
      length * switchedLongContinuousColumns length (length - short)
        (first * length) cap (second * length) cap := by
  have lengthPositive : 0 < length := by linarith
  have firstPositive : 0 < first := by linarith [firstWithin.1]
  have secondPositive : 0 < second := by linarith [secondWithin.1]
  have firstActive : (31 / 96 : ℝ) * length ≤ first * length :=
    mul_le_mul_of_nonneg_right firstWithin.1 lengthPositive.le
  have secondActive : (31 / 96 : ℝ) * length ≤ second * length :=
    mul_le_mul_of_nonneg_right secondWithin.1 lengthPositive.le
  have firstCap : first * length ≤ cap :=
    (mul_le_mul_of_nonneg_right firstWithin.2 lengthPositive.le).trans capBound
  have secondCap : second * length ≤ cap :=
    (mul_le_mul_of_nonneg_right secondWithin.2 lengthPositive.le).trans capBound
  have firstCover : length - short ≤ cap + first * length := cover.trans (add_le_add le_rfl firstActive)
  have secondCover : length - short ≤ cap + second * length := cover.trans (add_le_add le_rfl secondActive)
  rw [switchedLongContinuousColumns_eq_radialIntegral (mul_pos firstPositive lengthPositive)
    (mul_pos secondPositive lengthPositive) firstCap secondCap firstCover secondCover,
    ← integral_const_mul]
  have noTail (v : ℝ) (outside : v ∉ Iic (47 : ℝ)) :
      length * (switchedRadialQuartic length v *
        switchedLongGateDensity (length - short - v) (first * length) (second * length)) = 0 := by
    have large : (47 : ℝ) < v := lt_of_not_ge outside
    have notSupported : ¬ first * length + second * length < length - short - v := by
      have pos := add_pos (mul_pos firstPositive lengthPositive) (mul_pos secondPositive lengthPositive)
      linarith only [lengthUpper, shortLower, large, pos]
    rw [switchedLongGateDensity, ite_eq_right notSupported, mul_zero, mul_zero]
  have truncated := setIntegral_eq_integral_of_forall_compl_eq_zero
    (μ := volume.restrict (Ioi (0 : ℝ))) (s := Iic 47) noTail
  have intersection : Iic (47 : ℝ) ∩ Ioi 0 = Ioc 0 47 := by ext v; exact and_comm
  rw [Measure.restrict_restrict measurableSet_Iic, intersection] at truncated
  rw [← truncated, restrict_Ioc_eq_restrict_Icc, switchedRadialTimeMeasure]
  apply setIntegral_congr_fun measurableSet_Icc
  intro v inTime
  have formula := switchedRadialTotal_eq_pilot lengthLower lengthUpper shortLower inTime.1
  have scaled :=
    switchedLongGateDensity_scale_right (total := 1 - (short + v) / length) lengthPositive
      firstPositive secondPositive
  have factor : (1 - (short + v) / length) * length = length - short - v := by
    field_simp [lengthPositive.ne'] <;> ring
  rw [factor] at scaled
  change switchedRadialQuartic length v *
      switchedLongGateDensity (switchedRadialTotal length short v) first second =
    length * (switchedRadialQuartic length v *
      switchedLongGateDensity (length - short - v) (first * length) (second * length))
  rw [formula, scaled]
  field_simp [lengthPositive.ne'] <;> ring

/-- The actual continuous long-gate mean equals the physical radial kernel
with its short mark and normalization. -/
theorem switchedRadialLongGateMean_integrable {length short cap : ℝ}
    (lengthLower : 46.43 ≤ length) (lengthUpper : length ≤ 46.67)
    (shortLower : (3 / 32 : ℝ) * 46.43 ≤ short)
    (capBound : (65 / 192 : ℝ) * length ≤ cap)
    (cover : length - short ≤ cap + (31 / 96 : ℝ) * length) :
    Integrable (fun gates : ℝ × ℝ => switchedLongContinuousColumns length (length - short)
      (gates.1 * length) cap (gates.2 * length) cap)
      (switchedRadialGateMeasure.prod switchedRadialGateMeasure) := by
  let gatePair := switchedRadialGateMeasure.prod switchedRadialGateMeasure
  have gateSupport : ∀ᵐ gates ∂gatePair,
      gates ∈ Icc (31 / 96 : ℝ) (65 / 192) ×ˢ Icc (31 / 96 : ℝ) (65 / 192) := by
    unfold gatePair switchedRadialGateMeasure
    rw [Measure.prod_restrict]
    exact ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)
  have combined : Integrable (switchedRadialBoxIntegrand length short)
      (switchedRadialTimeMeasure.prod gatePair) :=
    switchedRadialBoxIntegrand_integrable (show 25 / 12 ≤ length by linarith) short
  have inner : Integrable (fun gates : ℝ × ℝ => ∫ v,
      switchedRadialBoxIntegrand length short (v, gates) ∂switchedRadialTimeMeasure) gatePair :=
    combined.integral_prod_right
  have nonzero : length ≠ 0 := by linarith
  apply (inner.const_mul length⁻¹).congr
  filter_upwards [gateSupport] with gates within
  rw [switchedRadialInner_eq_longColumns lengthLower lengthUpper shortLower capBound cover
    within.1 within.2, ← mul_assoc, inv_mul_cancel₀ nonzero, one_mul]

theorem switchedRadialFrozenKernel_eq_longGateMean {length short cap : ℝ}
    (lengthLower : 46.43 ≤ length) (lengthUpper : length ≤ 46.67)
    (shortLower : (3 / 32 : ℝ) * 46.43 ≤ short)
    (capBound : (65 / 192 : ℝ) * length ≤ cap)
    (cover : length - short ≤ cap + (31 / 96 : ℝ) * length) :
    switchedRadialFrozenKernel length short =
      (3 * length / 2) * switchedRadialShortMark length short *
        switchedRadialLongGateMean length (length - short) cap := by
  let gatePair := switchedRadialGateMeasure.prod switchedRadialGateMeasure
  have gateSupport : ∀ᵐ gates ∂gatePair,
      gates ∈ Icc (31 / 96 : ℝ) (65 / 192) ×ˢ Icc (31 / 96 : ℝ) (65 / 192) := by
    unfold gatePair switchedRadialGateMeasure
    rw [Measure.prod_restrict]
    exact ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)
  have integralReady : Integrable (switchedRadialBoxIntegrand length short)
      (switchedRadialTimeMeasure.prod gatePair) :=
    switchedRadialBoxIntegrand_integrable (show 25 / 12 ≤ length by linarith) short
  have interchange :
      (∫ z, switchedRadialBoxIntegrand length short z ∂switchedRadialBoxMeasure) =
        ∫ gates : ℝ × ℝ, ∫ v, switchedRadialBoxIntegrand length short (v, gates)
          ∂switchedRadialTimeMeasure ∂gatePair := by
    rw [show switchedRadialBoxMeasure = switchedRadialTimeMeasure.prod gatePair from rfl]
    rw [integral_prod _ integralReady]
    exact integral_integral_swap integralReady
  have physical :
      (∫ gates : ℝ × ℝ, ∫ v, switchedRadialBoxIntegrand length short (v, gates)
          ∂switchedRadialTimeMeasure ∂gatePair) =
        ∫ gates : ℝ × ℝ,
          length * switchedLongContinuousColumns length (length - short)
            (gates.1 * length) cap (gates.2 * length) cap ∂gatePair := by
    apply integral_congr_ae
    filter_upwards [gateSupport] with gates within
    exact switchedRadialInner_eq_longColumns lengthLower lengthUpper shortLower capBound cover
      within.1 within.2
  unfold switchedRadialFrozenKernel switchedRadialLongGateMean
  rw [interchange, physical, integral_const_mul]
  unfold gatePair
  ring

private theorem switchedRadialGateTime_eq_ae {length short : ℝ}
    (lengthLower : 46.43 ≤ length) (lengthUpper : length ≤ 46.67)
    (shortLower : (3 / 32 : ℝ) * 46.43 ≤ short) :
    (fun v => ∫ gates : ℝ × ℝ, switchedRadialBoxIntegrand length short (v, gates)
      ∂switchedRadialGateMeasure.prod switchedRadialGateMeasure) =ᵐ[switchedRadialTimeMeasure]
    (fun v => switchedRadialQuartic length v *
      ∫ gates : ℝ × ℝ, switchedLongGateDensity (1 - (short + v) / length) gates.1 gates.2
        ∂(volume.restrict (Icc (31 / 96 : ℝ) (65 / 192))).prod
          (volume.restrict (Icc (31 / 96 : ℝ) (65 / 192)))) := by
  have lengthPositive : 0 < length := by linarith
  unfold switchedRadialTimeMeasure
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc : MeasurableSet (Icc (0 : ℝ) 47))] with v within
  have ratioLower : (1 / 32 : ℝ) ≤ (short + v) / length := by
    apply (le_div_iff₀ lengthPositive).mpr
    linarith only [lengthUpper, shortLower, within.1]
  have cutoff : 1 - (short + v) / length ≤ 31 / 32 := by linarith
  simp only [switchedRadialBoxIntegrand, switchedRadialTotal, min_eq_right cutoff,
    integral_const_mul, switchedRadialGateMeasure]

theorem switchedRadialGateTime_integrable {length short : ℝ}
    (lengthLower : 46.43 ≤ length) (lengthUpper : length ≤ 46.67)
    (shortLower : (3 / 32 : ℝ) * 46.43 ≤ short) :
    IntegrableOn (fun v => switchedRadialQuartic length v *
      ∫ gates : ℝ × ℝ, switchedLongGateDensity (1 - (short + v) / length) gates.1 gates.2
        ∂(volume.restrict (Icc (31 / 96 : ℝ) (65 / 192))).prod
          (volume.restrict (Icc (31 / 96 : ℝ) (65 / 192)))) (Icc (0 : ℝ) 47) := by
  have integralReady := switchedRadialBoxIntegrand_integrable (show 25 / 12 ≤ length by linarith) short
  exact integralReady.integral_prod_left.congr (switchedRadialGateTime_eq_ae lengthLower lengthUpper shortLower)

theorem switchedRadialFrozenKernel_eq_gateIntegral {length short : ℝ}
    (lengthLower : 46.43 ≤ length) (lengthUpper : length ≤ 46.67)
    (shortLower : (3 / 32 : ℝ) * 46.43 ≤ short) :
    switchedRadialFrozenKernel length short =
      ((3 / 2 : ℝ) / ((65 / 192 : ℝ) - 31 / 96) ^ 2) *
        switchedRadialShortMark length short *
        ∫ v in Icc (0 : ℝ) 47, switchedRadialQuartic length v *
          ∫ gates : ℝ × ℝ, switchedLongGateDensity (1 - (short + v) / length) gates.1 gates.2
            ∂(volume.restrict (Icc (31 / 96 : ℝ) (65 / 192))).prod
              (volume.restrict (Icc (31 / 96 : ℝ) (65 / 192))) := by
  have integralReady := switchedRadialBoxIntegrand_integrable (show 25 / 12 ≤ length by linarith) short
  unfold switchedRadialFrozenKernel switchedRadialBoxMeasure
  rw [integral_prod _ integralReady]
  apply congrArg (((3 / 2 : ℝ) / ((65 / 192 : ℝ) - 31 / 96) ^ 2) *
    switchedRadialShortMark length short * ·)
  exact integral_congr_ae (switchedRadialGateTime_eq_ae lengthLower lengthUpper shortLower)

private theorem switchedRadialGatePair_mass :
    (switchedRadialGateMeasure.prod switchedRadialGateMeasure).real univ =
      (((65 / 192 : ℝ) - 31 / 96) ^ 2) := by
  rw [Measure.real, ← Set.univ_prod_univ, Measure.prod_prod,
    ENNReal.toReal_mul]
  have gate : switchedRadialGateMeasure.real univ = ((65 / 192 : ℝ) - 31 / 96) := by
    unfold switchedRadialGateMeasure
    rw [measureReal_restrict_apply MeasurableSet.univ, univ_inter,
      Real.volume_real_Icc_of_le (by norm_num)]
  change switchedRadialGateMeasure.real univ * switchedRadialGateMeasure.real univ = _
  rw [gate, pow_two]

private theorem switchedRadialGateComparator :
    let short := (3 / 32 : ℝ) * 46.67
    let raw := fun v => switchedRadialQuartic 46.67 v *
      switchedLongGateDensity (29 / 32 - v / 46.67) (65 / 192) (65 / 192)
    (((65 / 192 : ℝ) - 31 / 96) ^ 2) * (∫ v in (0 : ℝ)..3, raw v) ≤
      ∫ z, switchedRadialBoxIntegrand 46.67 short z ∂switchedRadialBoxMeasure := by
  intro short raw
  let comparison (z : switchedRadialBox) := (Icc (0 : ℝ) 3).indicator raw z.1
  have rawContinuous : Continuous raw := by
    have kernel := switchedLongGateDensity_continuous
      (by norm_num : (0 : ℝ) < 65 / 192) (by norm_num : (0 : ℝ) < 65 / 192)
    unfold raw switchedRadialQuartic switchedRadialBase
    fun_prop
  have cmpMeas : Measurable comparison :=
    (rawContinuous.measurable.indicator measurableSet_Icc).comp measurable_fst
  have boundsActual :=
    switchedRadialBoxIntegrand_bounds (length := 46.67) (short := short) (by norm_num)
  have comparisonBoth : ∀ᵐ z ∂switchedRadialBoxMeasure,
      0 ≤ comparison z ∧ comparison z ≤ switchedRadialBoxIntegrand 46.67 short z := by
    filter_upwards [switchedRadialBox_support, boundsActual] with z member bounded
    by_cases inside : z.1 ∈ Icc (0 : ℝ) 3
    · dsimp only [comparison]
      rw [indicator_of_mem inside]
      have quartic := switchedRadialQuartic_bounds (length := 46.67) (by norm_num) inside.1
      have gateNonnegative := switchedLongGateDensity_nonnegative (total := 29 / 32 - z.1 / 46.67)
        (by norm_num : (0 : ℝ) < 65 / 192) (by norm_num : (0 : ℝ) < 65 / 192)
      have radiusFormula : switchedRadialTotal 46.67 short z.1 = 29 / 32 - z.1 / 46.67 := by
        unfold switchedRadialTotal
        have totalEq : (1 : ℝ) - (short + z.1) / 46.67 = 29 / 32 - z.1 / 46.67 := by
          unfold short
          ring
        rw [totalEq, min_eq_right]
        have nonnegative := div_nonneg inside.1 (by norm_num : (0 : ℝ) ≤ 46.67)
        linarith
      have gateComparison := switchedLongGateDensity_anti_gates (total := 29 / 32 - z.1 / 46.67)
        (by linarith [member.2.1.1] : (0 : ℝ) < z.2.1)
        (by linarith [member.2.2.1] : (0 : ℝ) < z.2.2) member.2.1.2 member.2.2.2
      change 0 ≤ raw z.1 ∧ raw z.1 ≤ switchedRadialQuartic 46.67 z.1 *
        switchedLongGateDensity (switchedRadialTotal 46.67 short z.1) z.2.1 z.2.2
      rw [radiusFormula]
      exact ⟨mul_nonneg quartic.1 gateNonnegative, mul_le_mul_of_nonneg_left gateComparison quartic.1⟩
    · dsimp only [comparison]
      rw [indicator_of_notMem inside]
      exact ⟨le_rfl, bounded.1⟩
  have integrableComparison : Integrable comparison switchedRadialBoxMeasure :=
    Integrable.of_mem_Icc 0 4 cmpMeas.aemeasurable
      (by filter_upwards [comparisonBoth, boundsActual] with z pair actual
          exact ⟨pair.1, pair.2.trans actual.2⟩)
  have integrated := integral_mono_ae integrableComparison
    (switchedRadialBoxIntegrand_integrable (length := 46.67) (by norm_num) short)
    (comparisonBoth.mono fun _ bound => bound.2)
  have exactComparison :
      (∫ z, comparison z ∂switchedRadialBoxMeasure) =
        (((65 / 192 : ℝ) - 31 / 96) ^ 2) * (∫ v in (0 : ℝ)..3, raw v) := by
    rw [show switchedRadialBoxMeasure =
      switchedRadialTimeMeasure.prod (switchedRadialGateMeasure.prod switchedRadialGateMeasure) from rfl]
    rw [integral_prod _ integrableComparison]
    simp only [comparison, integral_const, smul_eq_mul, switchedRadialGatePair_mass, integral_const_mul]
    rw [switchedRadialTimeMeasure, integral_indicator measurableSet_Icc,
      Measure.restrict_restrict measurableSet_Icc, Set.inter_eq_left.mpr]
    · rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 3)]
      rw [restrict_Ioc_eq_restrict_Icc]
    · exact fun x member => ⟨member.1, member.2.trans (by norm_num)⟩
  rwa [exactComparison] at integrated

theorem switchedRadial_pay_cutoff_79 {short : ℝ} (before : short ≤ (3 / 32 : ℝ) * 46.67) :
    (0.2429 : ℝ) ≤ (78 / 79) * switchedRadialFrozenKernel 46.67 short := by
  let u := (3 / 32 : ℝ) * 46.67
  have mark : switchedRadialShortMark 46.67 u = 1 := by norm_num [switchedRadialShortMark, longColumnLowerRamp, u]
  have compare := switchedRadialGateComparator
  dsimp only at compare
  have coefficient : (0 : ℝ) < (((65 / 192 : ℝ) - 31 / 96) ^ 2) := by norm_num
  have body := mul_le_mul_of_nonneg_left compare
    (show (0 : ℝ) ≤ (3 / 2) / (((65 / 192 : ℝ) - 31 / 96) ^ 2) by positivity)
  have same :
      (∫ v in (0 : ℝ)..3, switchedRadialQuartic 46.67 v * switchedSharp79Kernel v) =
        (3 / 2 : ℝ) * ∫ v in (0 : ℝ)..3, switchedRadialQuartic 46.67 v *
          switchedLongGateDensity (29 / 32 - v / 46.67) (65 / 192) (65 / 192) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro v _
    unfold switchedSharp79Kernel
    ring
  have atCutoff :
      (∫ v in (0 : ℝ)..3, switchedRadialQuartic 46.67 v * switchedSharp79Kernel v) ≤
        switchedRadialFrozenKernel 46.67 u := by
    rw [same, switchedRadialFrozenKernel, mark, mul_one]
    convert body using 1
    field_simp [coefficient.ne'] <;> ring
  exact switched79_unit_payment.trans
    (mul_le_mul_of_nonneg_left (atCutoff.trans
      (switchedRadialFrozenKernel_antitone (by norm_num) before)) (by norm_num))

/-- Bound the actual radial kernel by the two lowest sharp gates and the
entire unweighted exponential mass. This also bounds the collision premium. -/
theorem switchedRadialFrozenKernel_le_sharp_lower {length short : ℝ}
    (lengthLower : 46.43 ≤ length) (lengthUpper : length ≤ 46.67)
    (shortLower : (3 / 32 : ℝ) * 46.43 ≤ short) :
    switchedRadialFrozenKernel length short ≤
      (1 / 4 : ℝ) * switchedLongGateDensity
        (1 - ((3 / 32 : ℝ) * 46.43) / 46.67) (31 / 96) (31 / 96) := by
  let start := (3 / 32 : ℝ) * 46.43
  let ceiling := 1 - start / 46.67
  let maxDensity := switchedLongGateDensity ceiling (31 / 96) (31 / 96)
  let area := ((65 / 192 : ℝ) - 31 / 96) ^ 2
  have startPositive : 0 < start := by norm_num [start]
  have areaPositive : 0 < area := by norm_num [area]
  have move := switchedRadialFrozenKernel_mono_length (show 25 / 12 ≤ length by linarith)
    lengthUpper (startPositive.le.trans shortLower)
  have down := switchedRadialFrozenKernel_antitone (length := 46.67) (by norm_num) shortLower
  apply (move.trans down).trans
  have maxPositive : 0 ≤ maxDensity :=
    switchedLongGateDensity_nonnegative (by norm_num) (by norm_num)
  have ceilingCap : ceiling ≤ 31 / 32 := by norm_num [ceiling, start]
  let upperIntegrand (z : switchedRadialBox) := switchedRadialBase z.1 * maxDensity
  have compare : ∀ᵐ z ∂switchedRadialBoxMeasure,
      switchedRadialBoxIntegrand 46.67 start z ≤ upperIntegrand z ∧ upperIntegrand z ∈ Icc 0 maxDensity := by
    filter_upwards [switchedRadialBox_support] with z member
    have timeNonnegative : 0 ≤ z.1 := member.1.1
    have basePositive : 0 ≤ switchedRadialBase z.1 :=
      sub_nonneg.mpr (exp_le_exp.mpr (by linarith))
    have baseUpper : switchedRadialBase z.1 ≤ 1 :=
      (sub_le_self _ (exp_pos _).le).trans (exp_le_one_iff.mpr (by linarith))
    have quarticBound : switchedRadialQuartic 46.67 z.1 ≤ switchedRadialBase z.1 := by
      unfold switchedRadialQuartic
      exact mul_le_of_le_one_right basePositive (sub_le_self _ (by positivity))
    have totalBound : switchedRadialTotal 46.67 start z.1 ≤ ceiling := by
      unfold switchedRadialTotal ceiling
      exact (min_le_right _ _).trans (sub_le_sub_left (div_le_div_of_nonneg_right
        (le_add_of_nonneg_right timeNonnegative) (by norm_num)) _)
    have densityBound :
        switchedLongGateDensity (switchedRadialTotal 46.67 start z.1) z.2.1 z.2.2 ≤ maxDensity := by
      exact (switchedLongGateDensity_mono_total_through member.2.1.1 member.2.2.1
        totalBound ceilingCap).trans (switchedLongGateDensity_anti_gates
          (by norm_num) (by norm_num) member.2.1.1 member.2.2.1)
    unfold switchedRadialBoxIntegrand upperIntegrand
    exact ⟨mul_le_mul quarticBound densityBound
      (switchedLongGateDensity_nonnegative (by linarith [member.2.1.1]) (by linarith [member.2.2.1]))
      basePositive, mul_nonneg basePositive maxPositive,
      (mul_le_mul_of_nonneg_right baseUpper maxPositive).trans_eq (one_mul _)⟩
  have upperMeasurable : Measurable upperIntegrand := by
    unfold upperIntegrand switchedRadialBase
    fun_prop
  have upperIntegrable : Integrable upperIntegrand switchedRadialBoxMeasure :=
    Integrable.of_mem_Icc 0 maxDensity upperMeasurable.aemeasurable (compare.mono fun _ h => h.2)
  have integralBound := integral_mono_ae
    (switchedRadialBoxIntegrand_integrable (length := 46.67) (by norm_num) start)
    upperIntegrable (compare.mono fun _ h => h.1)
  have exactUpper :
      (∫ z, upperIntegrand z ∂switchedRadialBoxMeasure) =
        area * maxDensity * (∫ v in (0 : ℝ)..47, switchedRadialBase v) := by
    rw [show switchedRadialBoxMeasure =
      switchedRadialTimeMeasure.prod (switchedRadialGateMeasure.prod switchedRadialGateMeasure) from rfl]
    rw [integral_prod _ upperIntegrable]
    simp only [upperIntegrand, integral_const, smul_eq_mul, switchedRadialGatePair_mass]
    change (∫ v, area * (switchedRadialBase v * maxDensity) ∂switchedRadialTimeMeasure) = _
    simp_rw [show ∀ v : ℝ, area * (switchedRadialBase v * maxDensity) =
        (area * maxDensity) * switchedRadialBase v from fun _ => by ring]
    rw [integral_const_mul, switchedRadialTimeMeasure, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 47),
      restrict_Ioc_eq_restrict_Icc]
  rw [exactUpper] at integralBound
  have integralTotal := integralBound.trans (mul_le_mul_of_nonneg_left
    (switchedRadialBase_mass_upper (by norm_num : (0 : ℝ) ≤ 47)) (mul_nonneg areaPositive.le maxPositive))
  have mark : switchedRadialShortMark 46.67 start = 1 := by
    norm_num [switchedRadialShortMark, longColumnLowerRamp, start]
  unfold switchedRadialFrozenKernel at *
  rw [mark, mul_one]
  change (3 / 2 / area) * (∫ z, switchedRadialBoxIntegrand 46.67 start z ∂switchedRadialBoxMeasure) ≤
    (1 / 4 : ℝ) * maxDensity
  refine (mul_le_mul_of_nonneg_left integralTotal (by positivity)).trans_eq ?_
  field_simp [areaPositive.ne'] <;> ring

#print axioms switchedRadialFrozenKernel_continuous
#print axioms switchedRadialFrozenKernel_antitone
#print axioms switchedRadialFrozenKernel_mono_length
#print axioms switchedRadialFrozenKernel_eq_longGateMean
#print axioms switchedRadial_pay_cutoff_79
#print axioms switchedRadialFrozenKernel_le_sharp_lower

end
end UnifiedSievePilot
