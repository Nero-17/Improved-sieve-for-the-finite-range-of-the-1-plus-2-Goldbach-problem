import ChenSections.MiddleRevisedLongKernelShape
import ChenSections.MiddleRevisedRadialQuadrature
import ChenSections.MiddleRevisedRadialWeightedBound
import ChenSections.SharedWindowsLongRectangle
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod

namespace ChenSections.MiddleRevised

open MeasureTheory Set Real

noncomputable section

/-- A linear lower ramp in the logarithmic prime coordinate. -/
def longColumnLowerRamp (lower upper position : ℝ) : ℝ :=
  min 1 (max 0 ((position - lower) / (upper - lower)))

/-- Uniform sharp lower gates recover the linear ramp, including at both knots. -/
theorem longColumnLowerRamp_eq_gate_average {lower upper : ℝ} (ordered : lower < upper)
    (position : ℝ) :
    longColumnLowerRamp lower upper position =
      (∫ gate in lower..upper, if gate < position then (1 : ℝ) else 0) / (upper - lower) := by
  have widthPositive := sub_pos.mpr ordered
  have indicator_eq : (fun gate : ℝ => if gate < position then (1 : ℝ) else 0) =
      (Iio position).indicator (fun _ => (1 : ℝ)) := by
    funext gate
    simp [Set.indicator_apply]
  rw [indicator_eq, intervalIntegral.integral_of_le ordered.le,
    setIntegral_indicator measurableSet_Iio, setIntegral_const, smul_eq_mul, mul_one]
  unfold longColumnLowerRamp
  by_cases below : position ≤ lower
  · have intersection : Ioc lower upper ∩ Iio position = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      exact fun _ member => (not_lt_of_ge (below.trans member.1.1.le)) member.2
    rw [intersection, measureReal_empty, zero_div,
      max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr below) widthPositive.le)]
    norm_num
  · by_cases above : upper < position
    · have intersection : Ioc lower upper ∩ Iio position = Ioc lower upper :=
        inter_eq_left.mpr fun _ member => member.2.trans_lt above
      have quotient : 1 ≤ (position - lower) / (upper - lower) :=
        (le_div_iff₀ widthPositive).mpr (by linarith)
      rw [intersection, Real.volume_real_Ioc_of_le ordered.le, div_self widthPositive.ne',
        max_eq_right (zero_le_one.trans quotient), min_eq_left quotient]
    · have middleLeft : lower < position := lt_of_not_ge below
      have middleRight : position ≤ upper := le_of_not_gt above
      have intersection : Ioc lower upper ∩ Iio position = Ioo lower position := by
        ext gate
        constructor
        · exact fun member => ⟨member.1.1, member.2⟩
        · exact fun member => ⟨⟨member.1, member.2.le.trans middleRight⟩, member.2⟩
      have quotientLower := div_nonneg (sub_nonneg.mpr middleLeft.le) widthPositive.le
      have quotientUpper : (position - lower) / (upper - lower) ≤ 1 :=
        (div_le_iff₀ widthPositive).mpr (by linarith)
      have volumeOpen : volume.real (Ioo lower position) = position - lower := by
        rw [Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr middleLeft.le)]
      rw [intersection, volumeOpen, max_eq_right quotientLower, min_eq_right quotientUpper]

private theorem integral_gate_displacement {lower upper : ℝ} :
    (∫ gate in lower..upper, upper - gate) = (upper - lower) ^ 2 / 2 := by
  have identityIntegrable : IntervalIntegrable (fun gate : ℝ => gate) volume lower upper :=
    continuous_id.intervalIntegrable _ _
  rw [intervalIntegral.integral_sub intervalIntegrable_const identityIntegrable,
    intervalIntegral.integral_const, smul_eq_mul, integral_id]
  ring

theorem uniformGate_mean_displacement {lower upper : ℝ} (ordered : lower < upper) :
    (∫ gate in lower..upper, upper - gate) / (upper - lower) = (upper - lower) / 2 := by
  rw [integral_gate_displacement]
  field_simp [ne_of_gt (sub_pos.mpr ordered)]

theorem uniformGatePairs_mean_displacement {firstLower firstUpper secondLower secondUpper : ℝ}
    (firstOrder : firstLower < firstUpper) (secondOrder : secondLower < secondUpper) :
    (∫ first in firstLower..firstUpper, ∫ second in secondLower..secondUpper,
      (firstUpper - first) + (secondUpper - second)) /
        ((firstUpper - firstLower) * (secondUpper - secondLower)) =
      (firstUpper - firstLower) / 2 + (secondUpper - secondLower) / 2 := by
  have secondIntegral (first : ℝ) :
      (∫ second in secondLower..secondUpper, (firstUpper - first) + (secondUpper - second)) =
        (secondUpper - secondLower) * (firstUpper - first) + (secondUpper - secondLower) ^ 2 / 2 := by
    have displacementIntegrable : IntervalIntegrable (fun second : ℝ => secondUpper - second)
        volume secondLower secondUpper := (continuous_const.sub continuous_id).intervalIntegrable _ _
    rw [intervalIntegral.integral_add intervalIntegrable_const displacementIntegrable,
      intervalIntegral.integral_const, smul_eq_mul, integral_gate_displacement]
  have firstDisplacementContinuous :
      Continuous (fun first : ℝ => (secondUpper - secondLower) * (firstUpper - first)) := by
    fun_prop
  simp_rw [secondIntegral]
  rw [intervalIntegral.integral_add (firstDisplacementContinuous.intervalIntegrable _ _)
    intervalIntegrable_const, intervalIntegral.integral_const_mul, integral_gate_displacement,
    intervalIntegral.integral_const, smul_eq_mul]
  field_simp [ne_of_gt (sub_pos.mpr firstOrder), ne_of_gt (sub_pos.mpr secondOrder)]

private theorem integral_longColumnQuarticWeight_le_mass {length center lower upper : ℝ}
    (lengthLarge : 25 / 12 < length) (ordered : lower ≤ upper) :
    (∫ x in lower..upper, longColumnQuarticWeight length center x) ≤ 1 / 6 := by
  have clamped_eq : (fun v : ℝ => quarticRadialDensity length (max 0 v)) =
      (Ioi (0 : ℝ)).indicator (quarticRadialDensity length) := by
    funext v
    by_cases positive : 0 < v
    · simp [positive, max_eq_right positive.le]
    · simp [positive, max_eq_left (le_of_not_gt positive), quarticRadialDensity]
  change (∫ x in lower..upper, (fun v : ℝ => quarticRadialDensity length (max 0 v)) (center - x)) ≤ _
  rw [intervalIntegral.integral_comp_sub_left (fun v => quarticRadialDensity length (max 0 v)) center,
    intervalIntegral.integral_of_le (sub_le_sub_left ordered center), clamped_eq,
    setIntegral_indicator measurableSet_Ioi]
  have nonnegative : 0 ≤ᵐ[(volume : Measure ℝ).restrict (Ioi 0)] quarticRadialDensity length :=
    (ae_restrict_iff' measurableSet_Ioi).mpr
      (Filter.Eventually.of_forall fun _ member => quarticRadialDensity_nonneg lengthLarge.le member.le)
  calc
    _ ≤ ∫ v in Ioi (0 : ℝ), quarticRadialDensity length v :=
      setIntegral_mono_set (s := Ioc (center - upper) (center - lower) ∩ Ioi 0)
        (quarticRadialDensity_integrable lengthLarge.le) nonnegative
        (Filter.Eventually.of_forall fun _ member => member.2)
    _ ≤ _ := by
      have lengthPositive : 0 < length := by linarith
      have correctionNonnegative : 0 ≤ 79 / (105 * length) := by positivity
      linarith only [quarticRadialDensity_mass length, correctionNonnegative]

/-- The continuous two-column integral with sharp lower gates. -/
def longQuarticContinuousColumns (length center firstLower firstUpper secondLower secondUpper : ℝ) : ℝ :=
  ∫ x in firstLower..firstUpper,
    (∫ y in secondLower..secondUpper, longColumnQuarticWeight length (center - y) x / y) / x

/-- Each unit of downward displacement in either lower gate costs at most `1/(6t²)`. -/
theorem longQuarticContinuousColumns_lowerGate_displacement
    {length center floor firstLower firstSharp firstUpper secondLower secondSharp secondUpper : ℝ}
    (lengthLarge : 25 / 12 < length) (floorPositive : 0 < floor)
    (firstAbove : floor ≤ firstLower) (secondAbove : floor ≤ secondLower)
    (firstMove : firstLower ≤ firstSharp) (secondMove : secondLower ≤ secondSharp)
    (firstOrder : firstSharp ≤ firstUpper) (secondOrder : secondSharp ≤ secondUpper) :
    longQuarticContinuousColumns length center firstLower firstUpper secondLower secondUpper -
      longQuarticContinuousColumns length center firstSharp firstUpper secondSharp secondUpper ≤
      ((firstSharp - firstLower) + (secondSharp - secondLower)) / (6 * floor ^ 2) := by
  let kernel (x y : ℝ) := longColumnQuarticWeight length (center - y) x / (x * y)
  have kernelSwap (x y : ℝ) : kernel x y = longColumnQuarticWeight length (center - x) y / (y * x) := by
    change quarticRadialDensity length (max 0 (center - y - x)) / (x * y) =
      quarticRadialDensity length (max 0 (center - x - y)) / (y * x)
    rw [show center - y - x = center - x - y by ring, mul_comm x y]
  have continuousNumerator : Continuous (fun z : ℝ × ℝ =>
      longColumnQuarticWeight length (center - z.2) z.1) := by
    unfold longColumnQuarticWeight quarticRadialDensity
    fun_prop
  have rectangleIntegrable {a b c d : ℝ} (firstFloor : floor ≤ a) (secondFloor : floor ≤ c) :
      Integrable (Function.uncurry kernel)
        ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c d))) := by
    apply ChenSections.LongWindows.rectangle_integrable
    exact continuousNumerator.continuousOn.div (continuous_fst.mul continuous_snd).continuousOn
      (fun z member => (mul_pos (floorPositive.trans_le (firstFloor.trans member.1.1))
        (floorPositive.trans_le (secondFloor.trans member.2.1))).ne')
  have sliceBound {coordinate a b localCenter : ℝ} (fixedAbove : floor ≤ coordinate)
      (lowerAbove : floor ≤ a) (ordered : a ≤ b) :
      (∫ x in a..b, longColumnQuarticWeight length localCenter x / (x * coordinate)) ≤
        1 / (6 * floor ^ 2) := by
    have denominatorContinuous : Continuous (fun x : ℝ => x * coordinate) := by fun_prop
    have dividedContinuous : ContinuousOn
        (fun x => longColumnQuarticWeight length localCenter x / (x * coordinate)) (Icc a b) :=
      (longColumnQuarticWeight_continuous length localCenter).continuousOn.div
        denominatorContinuous.continuousOn (fun x member =>
          (mul_pos (floorPositive.trans_le (lowerAbove.trans member.1))
            (floorPositive.trans_le fixedAbove)).ne')
    have scaledContinuous : Continuous (fun x => longColumnQuarticWeight length localCenter x / floor ^ 2) :=
      (longColumnQuarticWeight_continuous length localCenter).div_const _
    calc
      _ ≤ ∫ x in a..b, longColumnQuarticWeight length localCenter x / floor ^ 2 := by
        apply intervalIntegral.integral_mono_on ordered
          (dividedContinuous.intervalIntegrable_of_Icc ordered) (scaledContinuous.intervalIntegrable _ _)
        intro x member
        have coordinateLower := lowerAbove.trans member.1
        have denominatorBound : floor ^ 2 ≤ x * coordinate := by
          rw [pow_two]
          exact mul_le_mul coordinateLower fixedAbove floorPositive.le
            (floorPositive.trans_le coordinateLower).le
        exact div_le_div_of_nonneg_left (longColumnQuarticWeight_bounds lengthLarge x).1
          (pow_pos floorPositive 2) denominatorBound
      _ = (∫ x in a..b, longColumnQuarticWeight length localCenter x) / floor ^ 2 :=
        intervalIntegral.integral_div _ _
      _ ≤ (1 / 6) / floor ^ 2 :=
        div_le_div_of_nonneg_right (integral_longColumnQuarticWeight_le_mass lengthLarge ordered)
          (sq_nonneg floor)
      _ = _ := by ring
  have firstOuter {a b : ℝ} (lowerAbove : floor ≤ a) (ordered : a ≤ b) :
      IntervalIntegrable (fun x => ∫ y in secondLower..secondUpper, kernel x y) volume a b :=
    ChenSections.LongWindows.rectangle_slice_integrable ordered (secondMove.trans secondOrder)
      (rectangleIntegrable lowerAbove secondAbove)
  have secondOuter {a b : ℝ} (lowerAbove : floor ≤ a) (ordered : a ≤ b) :
      IntervalIntegrable (fun y => ∫ x in firstSharp..firstUpper, kernel x y) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ordered]
    simp only [IntegrableOn, intervalIntegral.integral_of_le firstOrder]
    exact (rectangleIntegrable (firstAbove.trans firstMove) lowerAbove).integral_prod_right
  have firstStrip := intervalIntegral.integral_mono_on firstMove (firstOuter firstAbove firstMove)
    (intervalIntegrable_const (c := 1 / (6 * floor ^ 2))) (fun x member => by
      simp_rw [kernelSwap x]
      exact sliceBound (firstAbove.trans member.1) secondAbove (secondMove.trans secondOrder))
  rw [intervalIntegral.integral_const, smul_eq_mul] at firstStrip
  have firstSplit := intervalIntegral.integral_add_adjacent_intervals
    (firstOuter firstAbove firstMove) (firstOuter (firstAbove.trans firstMove) firstOrder)
  have secondStrip := intervalIntegral.integral_mono_on secondMove (secondOuter secondAbove secondMove)
    (intervalIntegrable_const (c := 1 / (6 * floor ^ 2))) (fun y member =>
      sliceBound (secondAbove.trans member.1) (firstAbove.trans firstMove) firstOrder)
  rw [intervalIntegral.integral_const, smul_eq_mul] at secondStrip
  have secondSplit := intervalIntegral.integral_add_adjacent_intervals
    (secondOuter secondAbove secondMove) (secondOuter (secondAbove.trans secondMove) secondOrder)
  have swap {a : ℝ} (lowerAbove : floor ≤ a) (ordered : a ≤ secondUpper) :
      (∫ x in firstSharp..firstUpper, ∫ y in a..secondUpper, kernel x y) =
        ∫ y in a..secondUpper, ∫ x in firstSharp..firstUpper, kernel x y :=
    ChenSections.LongWindows.rectangle_swap firstOrder ordered
      (rectangleIntegrable (firstAbove.trans firstMove) lowerAbove)
  have raw_eq (a b c d : ℝ) :
      longQuarticContinuousColumns length center a b c d =
        ∫ x in a..b, ∫ y in c..d, kernel x y := by
    unfold longQuarticContinuousColumns
    apply intervalIntegral.integral_congr
    intro x _
    change (∫ y in c..d, longColumnQuarticWeight length (center - y) x / y) / x =
      ∫ y in c..d, kernel x y
    rw [← intervalIntegral.integral_div]
    apply intervalIntegral.integral_congr
    intro y _
    simp only [kernel, div_div, mul_comm y x]
  rw [raw_eq, raw_eq, swap (secondAbove.trans secondMove) secondOrder, add_div]
  have mixedSwap := swap secondAbove (secondMove.trans secondOrder)
  simp only [div_eq_mul_inv, one_mul] at firstStrip secondStrip ⊢
  linarith only [firstStrip, secondStrip, firstSplit, secondSplit, mixedSwap]

/-- The two wide lower ramps reduce to the three diagonal gates in R009. -/
theorem longGateDensity_pair_average_le_three_nodes {total lower upper : ℝ}
    (totalPositive : 0 < total) (lowerPositive : 0 < lower) (ordered : lower < upper) :
    (∫ first in lower..upper, ∫ second in lower..upper, longGateDensity total first second) /
        (upper - lower) ^ 2 ≤
      longGateDensity total lower lower / 4 +
        longGateDensity total ((lower + upper) / 2) ((lower + upper) / 2) / 2 +
        longGateDensity total upper upper / 4 := by
  let diagonal (gate : ℝ) := longGateDensity total gate gate
  let mixed (z : ℝ × ℝ) := longGateDensity total z.1 z.2
  let majorant (z : ℝ × ℝ) := (diagonal z.1 + diagonal z.2) / 2
  have mixedMeasurable : Measurable mixed := by
    unfold mixed longGateDensity
    exact Measurable.ite (measurableSet_lt (measurable_fst.add measurable_snd) measurable_const)
      (by fun_prop) measurable_const
  have diagonalMeasurable : Measurable diagonal :=
    mixedMeasurable.comp (by fun_prop : Measurable (fun gate : ℝ => (gate, gate)))
  have majorantMeasurable : Measurable majorant :=
    ((diagonalMeasurable.comp measurable_fst).add (diagonalMeasurable.comp measurable_snd)).div
      measurable_const
  have diagonalContinuous : ContinuousOn diagonal (Icc lower upper) :=
    (longGateDensity_diagonal_continuousOn totalPositive).mono
      (fun _ member => lowerPositive.trans_le member.1)
  have diagonalIntegrable : IntervalIntegrable diagonal volume lower upper :=
    diagonalContinuous.intervalIntegrable_of_Icc ordered.le
  obtain ⟨maximum, maximumBound⟩ := isCompact_Icc.bddAbove_image diagonalContinuous
  have mixedNonnegative {first second : ℝ} (firstPositive : 0 < first) (secondPositive : 0 < second) :
      0 ≤ longGateDensity total first second := by
    by_cases supported : first + second < total
    · rw [longGateDensity, ite_eq_left supported]
      apply div_nonneg (log_nonneg ?_) totalPositive.le
      apply (le_div_iff₀ (mul_pos firstPositive secondPositive)).mpr
      nlinarith [mul_nonneg totalPositive.le (show 0 ≤ total - first - second by linarith)]
    · rw [longGateDensity, ite_eq_right supported]
  let gateMeasure := (volume : Measure ℝ).restrict (Ioc lower upper)
  let : IsFiniteMeasure gateMeasure := isFiniteMeasure_restrict.mpr (by simp)
  have gateSupport : ∀ᵐ z ∂gateMeasure.prod gateMeasure,
      z ∈ (Ioc lower upper) ×ˢ (Ioc lower upper) := by
    dsimp only [gateMeasure]
    rw [Measure.prod_restrict]
    exact ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)
  have dominated (z : ℝ × ℝ) (member : z ∈ (Ioc lower upper) ×ˢ (Ioc lower upper)) :
      mixed z ≤ majorant z :=
    longGateDensity_le_diagonal_average totalPositive
      (lowerPositive.trans member.1.1) (lowerPositive.trans member.2.1)
  have majorantBound (z : ℝ × ℝ) (member : z ∈ (Ioc lower upper) ×ˢ (Ioc lower upper)) :
      majorant z ∈ Icc 0 maximum := by
    have firstBound := maximumBound (mem_image_of_mem diagonal (Ioc_subset_Icc_self member.1))
    have secondBound := maximumBound (mem_image_of_mem diagonal (Ioc_subset_Icc_self member.2))
    refine ⟨(mixedNonnegative (lowerPositive.trans member.1.1)
      (lowerPositive.trans member.2.1)).trans (dominated z member), ?_⟩
    change (diagonal z.1 + diagonal z.2) / 2 ≤ maximum
    linarith only [firstBound, secondBound]
  have mixedIntegrable : Integrable mixed (gateMeasure.prod gateMeasure) :=
    Integrable.of_mem_Icc 0 maximum mixedMeasurable.aemeasurable (gateSupport.mono fun z member =>
      ⟨mixedNonnegative (lowerPositive.trans member.1.1) (lowerPositive.trans member.2.1),
        (dominated z member).trans (majorantBound z member).2⟩)
  have majorantIntegrable : Integrable majorant (gateMeasure.prod gateMeasure) :=
    Integrable.of_mem_Icc 0 maximum majorantMeasurable.aemeasurable
      (gateSupport.mono majorantBound)
  have integralComparison := integral_mono_ae mixedIntegrable majorantIntegrable
    (gateSupport.mono dominated)
  rw [integral_prod mixed mixedIntegrable, integral_prod majorant majorantIntegrable] at integralComparison
  simp only [gateMeasure, mixed, majorant, ← intervalIntegral.integral_of_le ordered.le] at integralComparison
  have innerIntegral (first : ℝ) :
      (∫ second in lower..upper, (diagonal first + diagonal second) / 2) =
        ((upper - lower) * diagonal first + (∫ gate in lower..upper, diagonal gate)) / 2 := by
    rw [intervalIntegral.integral_div,
      intervalIntegral.integral_add (f := fun _ => diagonal first) intervalIntegrable_const diagonalIntegrable,
      intervalIntegral.integral_const, smul_eq_mul]
  have scaledDiagonalIntegrable : IntervalIntegrable (fun gate => (upper - lower) * diagonal gate)
      volume lower upper := (continuousOn_const.mul diagonalContinuous).intervalIntegrable_of_Icc ordered.le
  have majorantIntegral :
      (∫ first in lower..upper, ∫ second in lower..upper, (diagonal first + diagonal second) / 2) =
        (upper - lower) * (∫ gate in lower..upper, diagonal gate) := by
    simp_rw [innerIntegral]
    rw [intervalIntegral.integral_div,
      intervalIntegral.integral_add scaledDiagonalIntegrable intervalIntegrable_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [majorantIntegral] at integralComparison
  calc
    _ ≤ (upper - lower) * (∫ gate in lower..upper, diagonal gate) / (upper - lower)^2 :=
      div_le_div_of_nonneg_right integralComparison (sq_nonneg _)
    _ = (∫ gate in lower..upper, diagonal gate) / (upper - lower) := by
      field_simp [ne_of_gt (sub_pos.mpr ordered)]
    _ ≤ _ := longGateDensity_diagonal_average_le_three_nodes totalPositive lowerPositive ordered

#print axioms longColumnLowerRamp_eq_gate_average
#print axioms uniformGate_mean_displacement
#print axioms uniformGatePairs_mean_displacement
#print axioms longQuarticContinuousColumns_lowerGate_displacement
#print axioms longGateDensity_pair_average_le_three_nodes

end

end ChenSections.MiddleRevised
