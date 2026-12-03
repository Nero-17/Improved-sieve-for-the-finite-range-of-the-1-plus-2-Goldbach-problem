import RevisedReciprocalLogWideRamp
import ChenSections.MiddleRevisedLongRadialTransform
import ChenSections.MiddleRevisedWideRadial

namespace ChenSections.SectionFour

open MeasureTheory Set Real ChenSections.MiddleRevised

noncomputable section

/-- The fixed-sum density has degree `−1` under positive simultaneous dilation. -/
theorem longGateDensity_scale_right {scale total first second : ℝ}
    (scalePositive : 0 < scale) (firstPositive : 0 < first) (secondPositive : 0 < second) :
    longGateDensity (total * scale) (first * scale) (second * scale) =
      longGateDensity total first second / scale := by
  by_cases supported : first + second < total
  · have scaled : first * scale + second * scale < total * scale := by
      rw [← add_mul]
      exact mul_lt_mul_of_pos_right supported scalePositive
    have ratio : ((total * scale - first * scale) * (total * scale - second * scale)) /
        ((first * scale) * (second * scale)) = ((total - first) * (total - second)) / (first * second) := by
      field_simp [scalePositive.ne', firstPositive.ne', secondPositive.ne'] <;> ring
    rw [longGateDensity, ite_eq_left scaled, longGateDensity, ite_eq_left supported, ratio, div_div]
  · have scaled : ¬ first * scale + second * scale < total * scale := by
      rw [← add_mul]
      exact not_lt_of_ge (mul_le_mul_of_nonneg_right (le_of_not_gt supported) scalePositive.le)
    simp [longGateDensity, scaled, supported]

private theorem longGateDensity_joint_measurable :
    Measurable (fun p : ℝ × (ℝ × ℝ) => longGateDensity p.1 p.2.1 p.2.2) := by
  unfold longGateDensity
  exact Measurable.ite
    (measurableSet_lt ((measurable_fst.comp measurable_snd).add (measurable_snd.comp measurable_snd))
      measurable_fst) (by fun_prop) measurable_const

private theorem longGateDensity_mem_Icc_of_upper {size floor total first second : ℝ}
    (floorPositive : 0 < floor) (firstAbove : floor ≤ first) (secondAbove : floor ≤ second)
    (totalBelow : total ≤ size) :
    longGateDensity total first second ∈ Icc 0 (size ^ 2 / floor ^ 3) := by
  by_cases supported : first + second < total
  · have firstPositive := floorPositive.trans_le firstAbove
    have secondPositive := floorPositive.trans_le secondAbove
    have productPositive := mul_pos firstPositive secondPositive
    have totalPositive : 0 < total := by linarith
    have firstRemaining : 0 ≤ total - first := by linarith
    have secondRemaining : 0 ≤ total - second := by linarith
    have floorProduct : floor ^ 2 ≤ first * second := by
      rw [pow_two]
      exact mul_le_mul firstAbove secondAbove floorPositive.le firstPositive.le
    have ratioLower : 1 ≤ (total - first) * (total - second) / (first * second) := by
      apply (le_div_iff₀ productPositive).mpr
      nlinarith only [mul_nonneg totalPositive.le (show 0 ≤ total - first - second by linarith)]
    have ratioUpper : (total - first) * (total - second) / (first * second) ≤ size ^ 2 / floor ^ 2 := by
      calc
        _ ≤ size ^ 2 / (first * second) := by
          apply div_le_div_of_nonneg_right _ productPositive.le
          rw [pow_two]
          exact mul_le_mul (by linarith) (by linarith) secondRemaining (by linarith)
        _ ≤ _ := div_le_div_of_nonneg_left (sq_nonneg size) (pow_pos floorPositive 2) floorProduct
    have logUpper : log ((total - first) * (total - second) / (first * second)) ≤ size ^ 2 / floor ^ 2 :=
      ((log_le_sub_one_of_pos (zero_lt_one.trans_le ratioLower)).trans (sub_le_self _ zero_le_one)).trans ratioUpper
    rw [longGateDensity, ite_eq_left supported]
    refine ⟨div_nonneg (log_nonneg ratioLower) totalPositive.le, ?_⟩
    calc
      _ ≤ (size ^ 2 / floor ^ 2) / total := div_le_div_of_nonneg_right logUpper totalPositive.le
      _ ≤ (size ^ 2 / floor ^ 2) / floor :=
        div_le_div_of_nonneg_left (by positivity) floorPositive (by linarith)
      _ = _ := by rw [div_div, show floor ^ 3 = floor ^ 2 * floor by ring]
  · rw [longGateDensity, ite_eq_right supported]
    exact ⟨le_rfl, by positivity⟩

/-- The real logarithmic gates scale to the normalized average used in the radial argument. -/
theorem upperSwitchWide_physicalGateAverage_eq {length total : ℝ}
    (lengthPositive : 0 < length) (totalBelow : total ≤ length) :
    (∫ z : ℝ × ℝ, longGateDensity total z.1 z.2 ∂longGatePairMeasure ((31 / 96) * length)
        ((65 / 192) * length) ((31 / 96) * length) ((65 / 192) * length)) /
      (((65 / 192) * length) - ((31 / 96) * length)) ^ 2 = upperSwitchGateAverage (total / length) / length := by
  let lower : ℝ := 31 / 96
  let upper : ℝ := 65 / 192
  let gates := longGatePairMeasure (lower * length) (upper * length) (lower * length) (upper * length)
  let density (z : ℝ × ℝ) := longGateDensity total z.1 z.2
  have lowerPositive : 0 < lower := by norm_num [lower]
  have order : lower < upper := by norm_num [lower, upper]
  have physicalOrder := mul_le_mul_of_nonneg_right order.le lengthPositive.le
  have support : ∀ᵐ z ∂gates, z ∈ Ioc (lower * length) (upper * length) ×ˢ
      Ioc (lower * length) (upper * length) := by
    unfold gates longGatePairMeasure
    rw [Measure.prod_restrict]
    exact ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)
  have meas : Measurable density := longGateDensity_joint_measurable.comp
    (by fun_prop : Measurable (fun z : ℝ × ℝ => (total, z)))
  have integrable : Integrable density gates :=
    Integrable.of_mem_Icc 0 (length ^ 2 / (lower * length) ^ 3) meas.aemeasurable
      (support.mono fun _ member => longGateDensity_mem_Icc_of_upper
        (mul_pos lowerPositive lengthPositive) member.1.1.le member.2.1.le totalBelow)
  change (∫ z, density z ∂gates) / (upper * length - lower * length) ^ 2 = _
  have productIntegral : (∫ z, density z ∂gates) =
      ∫ x in Ioc (lower * length) (upper * length),
        ∫ y in Ioc (lower * length) (upper * length), density (x,y) :=
    integral_prod (μ := volume.restrict (Ioc (lower * length) (upper * length)))
      (ν := volume.restrict (Ioc (lower * length) (upper * length))) density integrable
  rw [productIntegral]
  simp only [← intervalIntegral.integral_of_le physicalOrder]
  have outerScaled :
      (∫ x in lower * length..upper * length,
        ∫ y in lower * length..upper * length, density (x,y)) =
      length * ∫ x in lower..upper, ∫ y in lower * length..upper * length, density (x * length,y) := by
    simpa only [smul_eq_mul] using (intervalIntegral.smul_integral_comp_mul_right
      (a := lower) (b := upper) (fun x => ∫ y in lower * length..upper * length, density (x,y)) length).symm
  have innerScaled (x : ℝ) :
      (∫ y in lower * length..upper * length, density (x * length,y)) =
        length * ∫ y in lower..upper, density (x * length, y * length) := by
    simpa only [smul_eq_mul] using (intervalIntegral.smul_integral_comp_mul_right
      (a := lower) (b := upper) (fun y => density (x * length,y)) length).symm
  rw [outerScaled]
  simp_rw [innerScaled]
  rw [intervalIntegral.integral_const_mul]
  have densityScale : (∫ x in lower..upper, ∫ y in lower..upper, density (x * length, y * length)) =
      ∫ x in lower..upper, ∫ y in lower..upper, longGateDensity (total / length) x y / length := by
    apply intervalIntegral.integral_congr
    intro x xIn
    apply intervalIntegral.integral_congr
    intro y yIn
    rw [uIcc_of_le order.le] at xIn yIn
    change longGateDensity total (x * length) (y * length) = _
    have scaled := longGateDensity_scale_right (total := total / length) lengthPositive
      (lowerPositive.trans_le xIn.1) (lowerPositive.trans_le yIn.1)
    simpa only [div_mul_cancel₀ _ lengthPositive.ne'] using scaled
  rw [densityScale]
  simp_rw [intervalIntegral.integral_div]
  unfold upperSwitchGateAverage
  change length * (length * ((∫ x in lower..upper, ∫ y in lower..upper,
    longGateDensity (total / length) x y) / length)) / (upper * length - lower * length) ^ 2 =
      ((∫ x in lower..upper, ∫ y in lower..upper, longGateDensity (total / length) x y) /
        (upper - lower) ^ 2) / length
  rw [show upper * length - lower * length = (upper - lower) * length by ring]
  field_simp [lengthPositive.ne', ne_of_gt (sub_pos.mpr order)] <;> ring

/-- A physical wide-ramped continuous long column has exactly the normalized radial density. -/
theorem upperSwitchWideContinuousAtShort_eq_radial_average {length short : ℝ}
    (minimumLength : 90 ≤ length) (shortAbove : (337 / 3600) * length ≤ short) :
    upperSwitchWideContinuousAtShort length (length - short) =
      ∫ v in Ioi (0 : ℝ), quarticRadialDensity length v *
        upperSwitchGateAverage (1 - (short + v) / length) / length := by
  let floor := (31 / 96 : ℝ) * length
  let ceiling := (65 / 192 : ℝ) * length
  let cap := upperSwitchLongCap length
  let gates := longGatePairMeasure floor ceiling floor ceiling
  let radial := (volume : Measure ℝ).restrict (Ioi (0 : ℝ))
  let kernel (p : (ℝ × ℝ) × ℝ) := quarticRadialDensity length p.2 *
    longGateDensity (length - short - p.2) p.1.1 p.1.2
  have lengthPositive : 0 < length := by linarith
  have quarticLength : 25 / 12 ≤ length := by linarith
  have shortPositive : 0 < short := (mul_pos (by norm_num : (0 : ℝ) < 337 / 3600) lengthPositive).trans_le shortAbove
  have floorPositive : 0 < floor := by dsimp [floor]; linarith
  have capAbove : ceiling ≤ cap := by dsimp [ceiling, cap, upperSwitchLongCap]; linarith
  have cover {gate : ℝ} (above : floor ≤ gate) : length - short ≤ cap + gate := by
    dsimp [floor] at above
    dsimp [cap, upperSwitchLongCap]
    linarith only [above, shortAbove]
  have kernelMeasurable : Measurable kernel := by
    have density := longGateDensity_joint_measurable.comp (by fun_prop : Measurable
      (fun p : (ℝ × ℝ) × ℝ => (length - short - p.2, p.1)))
    have weight : Measurable (fun p : (ℝ × ℝ) × ℝ => quarticRadialDensity length p.2) := by
      unfold quarticRadialDensity
      fun_prop
    exact weight.mul density
  have gateSupport : ∀ᵐ z ∂gates, z ∈ Ioc floor ceiling ×ˢ Ioc floor ceiling := by
    unfold gates longGatePairMeasure
    rw [Measure.prod_restrict]
    exact ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)
  have productSupport : ∀ᵐ p ∂gates.prod radial,
      p ∈ (Ioc floor ceiling ×ˢ Ioc floor ceiling) ×ˢ Ioi (0 : ℝ) := by
    unfold gates longGatePairMeasure radial
    rw [Measure.prod_restrict, Measure.prod_restrict]
    exact ae_restrict_mem ((measurableSet_Ioc.prod measurableSet_Ioc).prod measurableSet_Ioi)
  have radialIntegrable : Integrable (quarticRadialDensity length) radial :=
    quarticRadialDensity_integrable quarticLength
  have majorant := (radialIntegrable.comp_snd gates).const_mul (length ^ 2 / floor ^ 3)
  have kernelIntegrable : Integrable kernel (gates.prod radial) := by
    apply majorant.mono' kernelMeasurable.aestronglyMeasurable
    refine productSupport.mono fun p inside => ?_
    have radialPositive : 0 < p.2 := inside.2
    have weightNonnegative := quarticRadialDensity_nonneg quarticLength radialPositive.le
    have densityBound := longGateDensity_mem_Icc_of_upper floorPositive inside.1.1.1.le
      inside.1.2.1.le (show length - short - p.2 ≤ length by linarith only [shortPositive, radialPositive])
    change ‖quarticRadialDensity length p.2 * longGateDensity (length - short - p.2) p.1.1 p.1.2‖ ≤
      (length ^ 2 / floor ^ 3) * quarticRadialDensity length p.2
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg weightNonnegative densityBound.1)]
    exact mul_le_mul_of_nonneg_left densityBound.2 weightNonnegative |>.trans_eq (mul_comm _ _)
  have changeColumns :
      (∫ z : ℝ × ℝ, longQuarticContinuousColumns length (length - short) z.1 cap z.2 cap ∂gates) =
        ∫ z : ℝ × ℝ, ∫ v, kernel (z,v) ∂radial ∂gates := by
    apply integral_congr_ae
    refine gateSupport.mono fun z inside => ?_
    exact longQuarticContinuousColumns_eq_radialIntegral
      (floorPositive.trans inside.1.1) (floorPositive.trans inside.2.1)
      (inside.1.2.trans capAbove) (inside.2.2.trans capAbove) (cover inside.1.1.le) (cover inside.2.1.le)
  have swap := integral_integral_swap (f := fun z v => kernel (z,v)) kernelIntegrable
  have gateAverage (v : ℝ) (positive : 0 < v) :
      (∫ z : ℝ × ℝ, kernel (z,v) ∂gates) / (ceiling - floor) ^ 2 =
        quarticRadialDensity length v * upperSwitchGateAverage (1 - (short + v) / length) / length := by
    have average := upperSwitchWide_physicalGateAverage_eq lengthPositive
      (show length - short - v ≤ length by linarith)
    have argument : (length - short - v) / length = 1 - (short + v) / length := by
      field_simp [lengthPositive.ne'] <;> ring
    change (∫ z : ℝ × ℝ, quarticRadialDensity length v *
      longGateDensity (length - short - v) z.1 z.2 ∂gates) / (ceiling - floor) ^ 2 = _
    rw [integral_const_mul, mul_div_assoc, average, argument]
    ring
  change (∫ z : ℝ × ℝ, longQuarticContinuousColumns length (length - short) z.1 cap z.2 cap ∂gates) /
      (ceiling - floor) ^ 2 = _
  rw [changeColumns, swap, ← integral_div]
  exact setIntegral_congr_fun measurableSet_Ioi gateAverage

#print axioms longGateDensity_scale_right
#print axioms upperSwitchWide_physicalGateAverage_eq
#print axioms upperSwitchWideContinuousAtShort_eq_radial_average

end

end ChenSections.SectionFour
