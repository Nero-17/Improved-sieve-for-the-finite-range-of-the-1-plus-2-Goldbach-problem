import RevisedReciprocalLogRamp

namespace ChenSections.SectionFour

open UnifiedSievePilot (sprintTailRadialReciprocalFee sprintTailRadialReciprocalFee_nonneg
  sprintTailRadial_reciprocal_le sprintTailRadial_fee_le_oneThousandth)
open MeasureTheory Set Real ChenSections.MiddleRevised

noncomputable section

/-- The cap for either long logarithm after extending the lower ramps. -/
def upperSwitchLongCap (length : ℝ) : ℝ :=
  (1 - 337 / 3600 - 31 / 96) * length

/-- The short prime interval includes the physical lower endpoint. -/
def upperSwitchShortColumnPrimes (length : ℝ) : Finset ℕ :=
  (Finset.Icc ⌈exp ((337 / 3600) * length)⌉₊
    ⌊exp ((1 - 2 * (31 / 96)) * length)⌋₊).filter Nat.Prime

private theorem upperSwitchWide_gate_le_cap {length : ℝ} (minimumLength : 90 ≤ length) :
    (65 / 192) * length ≤ upperSwitchLongCap length := by
  unfold upperSwitchLongCap
  linarith

/-- A nonzero physical upper-switch summand lies in the extended short interval
and below both uniform long-column caps. -/
theorem upperSwitchWide_support {length short first second : ℝ} (minimumLength : 90 ≤ length)
    (shortPhysical : (3 / 32) * length - 1 / 80 ≤ short)
    (firstLower : (31 / 96) * length ≤ first) (secondLower : (31 / 96) * length ≤ second)
    (positiveWeight : 0 < longColumnQuarticWeight length (length - short - second) first) :
    (337 / 3600) * length ≤ short ∧ short ≤ (1 - 2 * (31 / 96)) * length ∧
      first ≤ upperSwitchLongCap length ∧ second ≤ upperSwitchLongCap length := by
  have shortLower : (337 / 3600) * length ≤ short := by linarith
  have below : short + first + second < length := by
    by_contra! above
    have nonpositive : length - short - second - first ≤ 0 := by linarith
    simp [longColumnQuarticWeight, max_eq_left nonpositive, quarticRadialDensity] at positiveWeight
  exact ⟨shortLower, by linarith, by unfold upperSwitchLongCap; linarith,
    by unfold upperSwitchLongCap; linarith⟩

private theorem upperSwitchWide_longLogRatio_le :
    log ((1 - 337 / 3600 - 31 / 96) / (31 / 96)) ≤ 0.6 := by
  apply (log_le_iff_le_exp (by norm_num)).mpr
  have series := sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 0.6 by norm_num) 4
  norm_num [Finset.sum_range_succ, Nat.factorial] at series
  linarith only [series]

/-- The two masses left over in successive upper-switch replacements sum to at most `1.3`. -/
theorem upperSwitchWide_remainingMass_bounds [GeneralizedRiemannHypothesis]
    {length firstGate secondGate : ℝ} (minimumLength : 280 ≤ length)
    (firstIn : firstGate ∈ Icc ((31 / 96) * length) ((65 / 192) * length))
    (secondIn : secondGate ∈ Icc ((31 / 96) * length) ((65 / 192) * length)) :
    0 ≤ reciprocalPrimeMass (exp secondGate) (exp (upperSwitchLongCap length)) +
      (log (upperSwitchLongCap length) - log firstGate) ∧
    reciprocalPrimeMass (exp secondGate) (exp (upperSwitchLongCap length)) +
      (log (upperSwitchLongCap length) - log firstGate) ≤ 1.3 := by
  have lengthPositive : 0 < length := by linarith
  have floorPositive : 0 < (31 / 96) * length := by positivity
  have threshold : 26 ≤ (31 / 96) * length := by linarith
  have capAbove := upperSwitchWide_gate_le_cap (by linarith only [minimumLength])
  have firstLogLe := log_le_log (floorPositive.trans_le firstIn.1) (firstIn.2.trans capAbove)
  have baseline (gate : ℝ) (above : (31 / 96) * length ≤ gate) :
      log (upperSwitchLongCap length) - log gate ≤ 0.6 := by
    calc
      _ ≤ log (upperSwitchLongCap length) - log ((31 / 96) * length) :=
        sub_le_sub_left (log_le_log floorPositive above) _
      _ = log ((1 - 337 / 3600 - 31 / 96) / (31 / 96)) := by
        have capConst : (1 - 337 / 3600 - 31 / 96 : ℝ) ≠ 0 := by norm_num
        have gateConst : (31 / 96 : ℝ) ≠ 0 := by norm_num
        unfold upperSwitchLongCap
        rw [log_div capConst gateConst, log_mul capConst lengthPositive.ne',
          log_mul gateConst lengthPositive.ne']
        ring
      _ ≤ _ := upperSwitchWide_longLogRatio_le
  have primeUpper := sprintTailRadial_reciprocal_le threshold secondIn.1 (secondIn.2.trans capAbove)
  have excessUpper : sprintTailRadialReciprocalFee ((31 / 96) * length) ≤ 0.001 :=
    sprintTailRadial_fee_le_oneThousandth threshold
  have primeNonnegative : 0 ≤ reciprocalPrimeMass (exp secondGate) (exp (upperSwitchLongCap length)) := by
    unfold reciprocalPrimeMass
    exact Finset.sum_nonneg (fun _ _ => by positivity)
  exact ⟨add_nonneg primeNonnegative (sub_nonneg.mpr firstLogLe), by
    linarith only [primeUpper, baseline firstGate firstIn.1, baseline secondGate secondIn.1, excessUpper]⟩

private theorem upperSwitchWide_shortLogRatio_le :
    log ((1 - 2 * (31 / 96)) / (93 / 1000)) ≤ 1.35 := by
  apply (log_le_iff_le_exp (by norm_num)).mpr
  have series := sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 1.35 by norm_num) 6
  norm_num [Finset.sum_range_succ, Nat.factorial] at series
  linarith only [series]

/-- The actual closed short-prime interval has reciprocal mass at most `1.4`. -/
theorem upperSwitchWide_shortMass_le [GeneralizedRiemannHypothesis] {length : ℝ}
    (minimumLength : 280 ≤ length) :
    (∑ prime ∈ upperSwitchShortColumnPrimes length, 1 / (prime : ℝ)) ≤ 1.4 := by
  let widerStart := (93 / 1000 : ℝ) * length
  have lengthPositive : 0 < length := by linarith
  have startAbove : 26 ≤ widerStart := by dsimp [widerStart]; linarith
  have logOrder : widerStart ≤ (1 - 2 * (31 / 96)) * length := by dsimp [widerStart]; linarith
  have widened : widerStart < (337 / 3600) * length := by dsimp [widerStart]; linarith
  have widenedBound := sprintTailRadial_reciprocal_le startAbove le_rfl logOrder
  have logRatio : log ((1 - 2 * (31 / 96)) * length) - log widerStart ≤ 1.35 := by
    dsimp [widerStart]
    rw [log_mul (by norm_num) lengthPositive.ne', log_mul (by norm_num) lengthPositive.ne']
    have ratio := upperSwitchWide_shortLogRatio_le
    rw [log_div (by norm_num) (by norm_num)] at ratio
    linarith only [ratio]
  have smallExcess := sprintTailRadial_fee_le_oneThousandth startAbove
  have subset : upperSwitchShortColumnPrimes length ⊆
      (Finset.Ioc ⌊exp widerStart⌋₊ ⌊exp ((1 - 2 * (31 / 96)) * length)⌋₊).filter Nat.Prime := by
    intro prime member
    simp only [upperSwitchShortColumnPrimes, Finset.mem_filter, Finset.mem_Icc, Nat.ceil_le] at member
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr
      ⟨(Nat.floor_lt (exp_pos _).le).mpr ((exp_lt_exp.mpr widened).trans_le member.1.1), member.1.2⟩,
      member.2⟩
  have included : (∑ prime ∈ upperSwitchShortColumnPrimes length, 1 / (prime : ℝ)) ≤
      reciprocalPrimeMass (exp widerStart) (exp ((1 - 2 * (31 / 96)) * length)) := by
    unfold reciprocalPrimeMass
    exact Finset.sum_le_sum_of_subset_of_nonneg subset (fun _ _ _ => by positivity)
  linarith only [included, widenedBound, logRatio, smallExcess]

private theorem upperSwitchWide_continuous_gate_integrable {length center : ℝ}
    (minimumLength : 90 ≤ length) :
    Integrable (fun z : ℝ × ℝ => longQuarticContinuousColumns length center z.1
      (upperSwitchLongCap length) z.2 (upperSwitchLongCap length))
      (longGatePairMeasure ((31 / 96) * length) ((65 / 192) * length)
        ((31 / 96) * length) ((65 / 192) * length)) := by
  let floor := (31 / 96 : ℝ) * length
  let ceiling := (65 / 192 : ℝ) * length
  let cap := upperSwitchLongCap length
  let gates := longGatePairMeasure floor ceiling floor ceiling
  let columns := longGatePairMeasure floor cap floor cap
  let kernel (u : ℝ × ℝ) :=
    longColumnQuarticWeight length (center - u.2) u.1 / (max floor u.1 * max floor u.2)
  let gated (z : (ℝ × ℝ) × (ℝ × ℝ)) :=
    if z.1.1 < z.2.1 ∧ z.1.2 < z.2.2 then kernel z.2 else 0
  have lengthLarge : 25 / 12 < length := by linarith
  have floorPositive : 0 < floor := by dsimp [floor]; linarith
  have capAbove : ceiling ≤ cap := upperSwitchWide_gate_le_cap minimumLength
  have denominatorPositive (u : ℝ × ℝ) : 0 < max floor u.1 * max floor u.2 :=
    mul_pos (floorPositive.trans_le (le_max_left _ _)) (floorPositive.trans_le (le_max_left _ _))
  have kernelContinuous : Continuous kernel := by
    have numerator : Continuous (fun u : ℝ × ℝ => longColumnQuarticWeight length (center - u.2) u.1) := by
      unfold longColumnQuarticWeight quarticRadialDensity
      fun_prop
    exact numerator.div (by fun_prop) (fun u => (denominatorPositive u).ne')
  have kernelBounds (u : ℝ × ℝ) : kernel u ∈ Icc 0 ((4 / 27) / floor ^ 2) := by
    have bounds := longColumnQuarticWeight_bounds (center := center - u.2) lengthLarge u.1
    have denom : floor ^ 2 ≤ max floor u.1 * max floor u.2 := by
      rw [pow_two]
      exact mul_le_mul (le_max_left _ _) (le_max_left _ _) floorPositive.le
        (floorPositive.le.trans (le_max_left _ _))
    refine ⟨div_nonneg bounds.1 (denominatorPositive u).le, ?_⟩
    exact (div_le_div_of_nonneg_right bounds.2 (denominatorPositive u).le).trans
      (div_le_div_of_nonneg_left (by norm_num) (pow_pos floorPositive 2) denom)
  have gatedMeasurable : Measurable gated := by
    unfold gated
    exact Measurable.ite
      ((measurableSet_lt (by fun_prop : Measurable (fun z : (ℝ × ℝ) × (ℝ × ℝ) => z.1.1))
          (by fun_prop : Measurable (fun z : (ℝ × ℝ) × (ℝ × ℝ) => z.2.1))).inter
        (measurableSet_lt (by fun_prop : Measurable (fun z : (ℝ × ℝ) × (ℝ × ℝ) => z.1.2))
          (by fun_prop : Measurable (fun z : (ℝ × ℝ) × (ℝ × ℝ) => z.2.2))))
      (kernelContinuous.measurable.comp measurable_snd) measurable_const
  have gatedIntegrable : Integrable gated (gates.prod columns) := by
    apply Integrable.of_mem_Icc 0 ((4 / 27) / floor ^ 2) gatedMeasurable.aemeasurable
    exact Filter.Eventually.of_forall fun z => by
      unfold gated
      split_ifs
      · exact kernelBounds z.2
      · exact ⟨le_rfl, by positivity⟩
  have gateSupport : ∀ᵐ z ∂gates, z ∈ Ioc floor ceiling ×ˢ Ioc floor ceiling := by
    unfold gates longGatePairMeasure
    rw [Measure.prod_restrict]
    exact ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)
  change Integrable (fun z : ℝ × ℝ => longQuarticContinuousColumns length center z.1 cap z.2 cap) gates
  apply gatedIntegrable.integral_prod_left.congr
  refine gateSupport.mono fun z member => ?_
  have firstOrder := member.1.2.trans capAbove
  have secondOrder := member.2.2.trans capAbove
  have gateMeasurable : MeasurableSet (Ioi z.1 ×ˢ Ioi z.2) := measurableSet_Ioi.prod measurableSet_Ioi
  have gated_eq : (fun u => gated (z,u)) = (Ioi z.1 ×ˢ Ioi z.2).indicator kernel := by
    funext u
    by_cases inside : z.1 < u.1 ∧ z.2 < u.2 <;> simp [gated, inside]
  have sectionEq : (Ioi z.1 ×ˢ Ioi z.2) ∩ (Ioc floor cap ×ˢ Ioc floor cap) =
      (Ioc z.1 cap ×ˢ Ioc z.2 cap) := by
    ext u
    constructor
    · exact fun hu => ⟨⟨hu.1.1, hu.2.1.2⟩, ⟨hu.1.2, hu.2.2.2⟩⟩
    · exact fun hu => ⟨⟨hu.1.1, hu.2.1⟩,
        ⟨⟨member.1.1.trans hu.1.1, hu.1.2⟩, ⟨member.2.1.trans hu.2.1, hu.2.2⟩⟩⟩
  have sectionIntegrable : Integrable kernel
      ((volume.restrict (Ioc z.1 cap)).prod (volume.restrict (Ioc z.2 cap))) :=
    ChenSections.LongWindows.rectangle_integrable (f := fun x y => kernel (x, y)) kernelContinuous.continuousOn
  change (∫ u, gated (z, u) ∂columns) =
    longQuarticContinuousColumns length center z.1 cap z.2 cap
  rw [gated_eq, integral_indicator gateMeasurable]
  unfold columns longGatePairMeasure
  rw [Measure.prod_restrict, Measure.restrict_restrict gateMeasurable, sectionEq, ← Measure.prod_restrict,
    integral_prod kernel sectionIntegrable]
  simp only [← intervalIntegral.integral_of_le firstOrder, ← intervalIntegral.integral_of_le secondOrder]
  unfold longQuarticContinuousColumns
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le firstOrder] at hx
  change (∫ y in z.2..cap, kernel (x,y)) =
    (∫ y in z.2..cap, longColumnQuarticWeight length (center - y) x / y) / x
  rw [← intervalIntegral.integral_div]
  apply intervalIntegral.integral_congr
  intro y hy
  rw [uIcc_of_le secondOrder] at hy
  simp only [kernel, max_eq_right (member.1.1.le.trans hx.1),
    max_eq_right (member.2.1.le.trans hy.1), div_div, mul_comm y x]

/-- The continuous long columns averaged over the physical wide lower gates. -/
def upperSwitchWideContinuousAtShort (length center : ℝ) : ℝ :=
  (∫ z : ℝ × ℝ, longQuarticContinuousColumns length center z.1 (upperSwitchLongCap length)
      z.2 (upperSwitchLongCap length) ∂longGatePairMeasure ((31 / 96) * length) ((65 / 192) * length)
        ((31 / 96) * length) ((65 / 192) * length)) /
    (((65 / 192) * length) - ((31 / 96) * length)) ^ 2

/-- The wide-ramped finite long columns, at a fixed short logarithm. -/
def upperSwitchWideRampedAtShort (length center : ℝ) : ℝ :=
  longQuarticRampedPrimeColumns length center ((31 / 96) * length) ((65 / 192) * length)
    (upperSwitchLongCap length) ((31 / 96) * length) ((65 / 192) * length) (upperSwitchLongCap length)

/-- Both prime columns can be replaced throughout the wide gate average. -/
theorem upperSwitchWide_rampedAtShort_le [GeneralizedRiemannHypothesis] {length center : ℝ}
    (minimumLength : 280 ≤ length) :
    upperSwitchWideRampedAtShort length center ≤ upperSwitchWideContinuousAtShort length center +
      (4 / 27) * sprintTailRadialReciprocalFee ((31 / 96) * length) * 1.3 := by
  let floor := (31 / 96 : ℝ) * length
  let ceiling := (65 / 192 : ℝ) * length
  let cap := upperSwitchLongCap length
  let gates := longGatePairMeasure floor ceiling floor ceiling
  let fee := (4 / 27) * sprintTailRadialReciprocalFee floor * 1.3
  let sharp (z : ℝ × ℝ) := longQuarticSharpPrimeColumns length center z.1 cap z.2 cap
  let continuous (z : ℝ × ℝ) := longQuarticContinuousColumns length center z.1 cap z.2 cap
  have lengthLarge : 25 / 12 < length := by linarith
  have order : floor < ceiling := by dsimp [floor, ceiling]; linarith
  have threshold : 26 ≤ floor := by dsimp [floor]; linarith
  have excessNonnegative : 0 ≤ sprintTailRadialReciprocalFee floor :=
    sprintTailRadialReciprocalFee_nonneg (by dsimp [floor]; linarith)
  have capAbove : ceiling ≤ cap := upperSwitchWide_gate_le_cap (by linarith only [minimumLength])
  have sharpIntegrable : Integrable sharp gates :=
    (longQuarticRampedPrimeColumns_gateAverage (center := center) (firstUpper := cap) (secondUpper := cap)
      lengthLarge order order).1
  have continuousIntegrable : Integrable continuous gates := upperSwitchWide_continuous_gate_integrable (by linarith only [minimumLength])
  have constantIntegrable : Integrable (fun _ : ℝ × ℝ => fee) gates := integrable_const _
  have gateSupport : ∀ᵐ z ∂gates, z ∈ Ioc floor ceiling ×ˢ Ioc floor ceiling := by
    unfold gates longGatePairMeasure
    rw [Measure.prod_restrict]
    exact ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)
  have pointwise : sharp ≤ᵐ[gates] (fun z => continuous z + fee) := by
    refine gateSupport.mono fun z member => ?_
    have replacement := longQuarticSharpPrimeColumns_sub_integral_le_mass (center := center)
      lengthLarge threshold member.1.1.le member.2.1.le (member.1.2.trans capAbove) (member.2.2.trans capAbove)
    have residual := (upperSwitchWide_remainingMass_bounds minimumLength
      (Ioc_subset_Icc_self member.1) (Ioc_subset_Icc_self member.2)).2
    have product := mul_le_mul_of_nonneg_left residual
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4 / 27) excessNonnegative)
    change sharp z - continuous z ≤ _ at replacement
    change sharp z ≤ continuous z + fee
    dsimp only [fee]
    linarith only [replacement, product]
  have comparison := integral_mono_ae sharpIntegrable (continuousIntegrable.add constantIntegrable) pointwise
  simp only [Pi.add_apply] at comparison
  have constantIntegral : (∫ _ : ℝ × ℝ, fee ∂gates) = (ceiling - floor) ^ 2 * fee := by
    unfold gates longGatePairMeasure
    rw [integral_prod _ constantIntegrable]
    simp only [setIntegral_const, Real.volume_real_Ioc_of_le order.le,
      smul_eq_mul, pow_two, mul_assoc]
  rw [integral_add continuousIntegrable constantIntegrable, constantIntegral] at comparison
  have average := (longQuarticRampedPrimeColumns_gateAverage (center := center) (firstUpper := cap)
    (secondUpper := cap) lengthLarge order order).2
  change (∫ z, sharp z ∂gates) / ((ceiling - floor) * (ceiling - floor)) =
    upperSwitchWideRampedAtShort length center at average
  change upperSwitchWideRampedAtShort length center ≤ (∫ z, continuous z ∂gates) /
    (ceiling - floor) ^ 2 + fee
  rw [← average, ← pow_two]
  calc
    _ ≤ ((∫ z, continuous z ∂gates) + (ceiling - floor) ^ 2 * fee) / (ceiling - floor) ^ 2 :=
      div_le_div_of_nonneg_right comparison (sq_nonneg _)
    _ = _ := by
      field_simp [ne_of_gt (sub_pos.mpr order)] <;> ring

/-- The raw wide-ramped principal before the Selberg multiplier. -/
def upperSwitchWideRampedPrincipal (length : ℝ) : ℝ :=
  (3 * length / 2) * ∑ prime ∈ upperSwitchShortColumnPrimes length,
    upperSwitchWideRampedAtShort length (length - log (prime : ℝ)) / (prime : ℝ)

/-- Only the long variables are integrated at this stage. -/
def upperSwitchWideContinuousPrimePrincipal (length : ℝ) : ℝ :=
  (3 * length / 2) * ∑ prime ∈ upperSwitchShortColumnPrimes length,
    upperSwitchWideContinuousAtShort length (length - log (prime : ℝ)) / (prime : ℝ)


#print axioms upperSwitchWide_rampedAtShort_le

end

end ChenSections.SectionFour
