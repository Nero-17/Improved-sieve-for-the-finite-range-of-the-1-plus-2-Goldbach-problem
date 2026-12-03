import RevisedReciprocalLogWideRamp
import SprintCentralSwitchedLongReciprocal

namespace ChenSections.SectionFour

open UnifiedSievePilot MeasureTheory Set Real ChenSections.MiddleRevised
open private integral_integral_sub_le_of_column_discrepancies from RevisedReciprocalLogDoubleMeasure
open private longColumnPrimes longQuarticPrimePairWeight from RevisedReciprocalLogRamp
open private upperSwitchWide_gate_le_cap upperSwitchWide_longLogRatio_le upperSwitchWide_continuous_gate_integrable
  from RevisedReciprocalLogWideRamp

noncomputable section

private theorem centralSwitched_longPrimeColumn_le [GeneralizedRiemannHypothesis]
    {weight : ℝ → ℝ} {threshold lower upper maximumHeight : ℝ}
    (thresholdBound : 26 ≤ threshold) (lowerAbove : threshold ≤ lower) (ordered : lower ≤ upper)
    (continuousWeight : Continuous weight) (maximumHeight_nonneg : 0 ≤ maximumHeight)
    (nonnegative : ∀ u ∈ Icc lower upper, 0 ≤ weight u)
    (bounded : ∀ u ∈ Icc lower upper, weight u ≤ maximumHeight)
    (levelOrderConnected : ∀ height ∈ Ioc 0 maximumHeight,
      OrdConnected ({u | height ≤ weight u} ∩ Icc lower upper)) :
    (∑ prime ∈ (Finset.Ioc ⌊exp lower⌋₊ ⌊exp upper⌋₊).filter Nat.Prime,
      weight (log (prime : ℝ)) / (prime : ℝ)) -
      (∫ u in lower..upper, weight u / u) ≤ maximumHeight * centralSwitchedSchoenfeldFee threshold := by
  have thresholdPositive : 0 < threshold := by linarith
  apply longPrimeColumn_sub_integral_le_of_log_discrepancy
    (thresholdPositive.trans_le lowerAbove) ordered continuousWeight maximumHeight_nonneg
    (centralSwitchedSchoenfeldFee_nonneg thresholdPositive.le) nonnegative bounded levelOrderConnected
  · intro left right interior orderedEndpoints _
    exact centralSwitched_long_reciprocalClosed_le thresholdBound (lowerAbove.trans_lt interior) orderedEndpoints
  · intro right orderedEndpoints _
    exact centralSwitched_long_reciprocal_le thresholdBound lowerAbove orderedEndpoints

/-- The R009 long-column replacement for the quartic radial weight. -/
private theorem centralSwitched_quarticLongColumn_le [GeneralizedRiemannHypothesis]
    {length center threshold lower upper : ℝ}
    (lengthLarge : 25 / 12 < length) (thresholdBound : 26 ≤ threshold)
    (lowerAbove : threshold ≤ lower) (ordered : lower ≤ upper) :
    (∑ prime ∈ (Finset.Ioc ⌊exp lower⌋₊ ⌊exp upper⌋₊).filter Nat.Prime,
      longColumnQuarticWeight length center (log (prime : ℝ)) / (prime : ℝ)) -
      (∫ u in lower..upper, longColumnQuarticWeight length center u / u) ≤
        (4 / 27) * centralSwitchedSchoenfeldFee threshold := by
  apply centralSwitched_longPrimeColumn_le thresholdBound lowerAbove ordered
    (longColumnQuarticWeight_continuous length center) (by norm_num)
    (fun u _ => (longColumnQuarticWeight_bounds (center := center) lengthLarge u).1)
    (fun u _ => (longColumnQuarticWeight_bounds (center := center) lengthLarge u).2)
  intro height member
  exact (longColumnQuarticWeight_level_ordConnected lengthLarge member.1).inter inferInstance

private theorem centralSwitched_doubleLongColumn_le [GeneralizedRiemannHypothesis]
    {length center threshold firstLower firstUpper secondLower secondUpper : ℝ}
    (lengthLarge : 25 / 12 < length) (thresholdBound : 26 ≤ threshold)
    (firstAbove : threshold ≤ firstLower) (secondAbove : threshold ≤ secondLower)
    (firstOrder : firstLower ≤ firstUpper) (secondOrder : secondLower ≤ secondUpper) :
    (∑ secondPrime ∈ (Finset.Ioc ⌊exp secondLower⌋₊ ⌊exp secondUpper⌋₊).filter Nat.Prime,
      (∑ firstPrime ∈ (Finset.Ioc ⌊exp firstLower⌋₊ ⌊exp firstUpper⌋₊).filter Nat.Prime,
        longColumnQuarticWeight length (center - log (secondPrime : ℝ)) (log (firstPrime : ℝ)) /
          (firstPrime : ℝ)) / (secondPrime : ℝ)) -
      (∫ x in firstLower..firstUpper,
        (∫ y in secondLower..secondUpper, longColumnQuarticWeight length (center - y) x / y) / x) ≤
      (4 / 27) * centralSwitchedSchoenfeldFee threshold *
        (reciprocalPrimeMass (exp secondLower) (exp secondUpper) + (log firstUpper - log firstLower)) := by
  have firstPositive : 0 < firstLower := by linarith
  have secondPositive : 0 < secondLower := by linarith
  let firstPrime := (longPrimeLogMeasure firstUpper).restrict (Ioc firstLower firstUpper)
  let secondPrime := (longPrimeLogMeasure secondUpper).restrict (Ioc secondLower secondUpper)
  let firstContinuous := longColumnReciprocalMeasure.restrict (Ioc firstLower firstUpper)
  let secondContinuous := longColumnReciprocalMeasure.restrict (Ioc secondLower secondUpper)
  let : IsFiniteMeasure firstPrime :=
    isFiniteMeasure_restrict.mpr (longColumnAtomicMeasure_ne_top _ _ _ _)
  let : IsFiniteMeasure secondPrime :=
    isFiniteMeasure_restrict.mpr (longColumnAtomicMeasure_ne_top _ _ _ _)
  let : IsFiniteMeasure firstContinuous := isFiniteMeasure_restrict.mpr
    (ne_top_of_le_ne_top (longColumnReciprocalMeasure_Icc_ne_top firstPositive)
      (measure_mono Ioc_subset_Icc_self))
  let : IsFiniteMeasure secondContinuous := isFiniteMeasure_restrict.mpr
    (ne_top_of_le_ne_top (longColumnReciprocalMeasure_Icc_ne_top secondPositive)
      (measure_mono Ioc_subset_Icc_self))
  let kernel (z : ℝ × ℝ) := longColumnQuarticWeight length (center - z.2) z.1
  have kernelContinuous : Continuous kernel := by
    unfold kernel longColumnQuarticWeight quarticRadialDensity
    fun_prop
  have kernelSwap (x y : ℝ) : kernel (x, y) = longColumnQuarticWeight length (center - x) y := by
    change quarticRadialDensity length (max 0 (center - y - x)) =
      quarticRadialDensity length (max 0 (center - x - y))
    rw [show center - y - x = center - x - y by ring]
  have firstSlice (y : ℝ) : (∫ x, kernel (x, y) ∂firstPrime) -
      (∫ x, kernel (x, y) ∂firstContinuous) ≤ (4 / 27) * centralSwitchedSchoenfeldFee threshold := by
    change (∫ x in Ioc firstLower firstUpper, longColumnQuarticWeight length (center - y) x
        ∂longPrimeLogMeasure firstUpper) -
      (∫ x in Ioc firstLower firstUpper, longColumnQuarticWeight length (center - y) x
        ∂longColumnReciprocalMeasure) ≤ _
    rw [integral_longPrimeLogMeasure_Ioc, integral_longColumnReciprocalMeasure _ measurableSet_Ioc
      (fun _ member => firstPositive.trans member.1), ← intervalIntegral.integral_of_le firstOrder]
    exact centralSwitched_quarticLongColumn_le lengthLarge thresholdBound firstAbove firstOrder
  have secondSlice (x : ℝ) : (∫ y, kernel (x, y) ∂secondPrime) -
      (∫ y, kernel (x, y) ∂secondContinuous) ≤ (4 / 27) * centralSwitchedSchoenfeldFee threshold := by
    simp_rw [kernelSwap]
    change (∫ y in Ioc secondLower secondUpper, longColumnQuarticWeight length (center - x) y
        ∂longPrimeLogMeasure secondUpper) -
      (∫ y in Ioc secondLower secondUpper, longColumnQuarticWeight length (center - x) y
        ∂longColumnReciprocalMeasure) ≤ _
    rw [integral_longPrimeLogMeasure_Ioc, integral_longColumnReciprocalMeasure _ measurableSet_Ioc
      (fun _ member => secondPositive.trans member.1), ← intervalIntegral.integral_of_le secondOrder]
    exact centralSwitched_quarticLongColumn_le lengthLarge thresholdBound secondAbove secondOrder
  have comparison := integral_integral_sub_le_of_column_discrepancies kernelContinuous
    (fun z => longColumnQuarticWeight_bounds lengthLarge z.1) firstSlice secondSlice
  have primeMass : secondPrime.real univ = reciprocalPrimeMass (exp secondLower) (exp secondUpper) := by
    change ((longPrimeLogMeasure secondUpper).restrict (Ioc secondLower secondUpper)).real univ = _
    rw [measureReal_restrict_apply MeasurableSet.univ, univ_inter, longPrimeLogMeasure_real_Ioc le_rfl]
  have continuousMass : firstContinuous.real univ = log firstUpper - log firstLower := by
    change (longColumnReciprocalMeasure.restrict (Ioc firstLower firstUpper)).real univ = _
    rw [measureReal_restrict_apply MeasurableSet.univ, univ_inter,
      longColumnReciprocalMeasure_real_Ioc firstPositive firstOrder]
  rw [primeMass, continuousMass, ← mul_add] at comparison
  dsimp only [kernel, firstPrime, secondPrime, firstContinuous, secondContinuous] at comparison
  rw [integral_longPrimeLogMeasure_Ioc (lower := secondLower) (upper := secondUpper),
    integral_longColumnReciprocalMeasure _ (range := Ioc firstLower firstUpper) measurableSet_Ioc
      (fun _ member => firstPositive.trans member.1), ← intervalIntegral.integral_of_le firstOrder]
    at comparison
  simp_rw [integral_longPrimeLogMeasure_Ioc,
    integral_longColumnReciprocalMeasure _ (range := Ioc secondLower secondUpper) measurableSet_Ioc
      (fun _ member => secondPositive.trans member.1), ← intervalIntegral.integral_of_le secondOrder]
    at comparison
  exact comparison


private theorem centralSwitched_sharpLongColumns_le [GeneralizedRiemannHypothesis]
    {length center threshold firstGate firstUpper secondGate secondUpper : ℝ}
    (lengthLarge : 25 / 12 < length) (thresholdBound : 26 ≤ threshold)
    (firstAbove : threshold ≤ firstGate) (secondAbove : threshold ≤ secondGate)
    (firstOrder : firstGate ≤ firstUpper) (secondOrder : secondGate ≤ secondUpper) :
    longQuarticSharpPrimeColumns length center firstGate firstUpper secondGate secondUpper -
      longQuarticContinuousColumns length center firstGate firstUpper secondGate secondUpper ≤
      (4 / 27) * centralSwitchedSchoenfeldFee threshold *
        (reciprocalPrimeMass (exp secondGate) (exp secondUpper) + (log firstUpper - log firstGate)) := by
  simpa only [longQuarticSharpPrimeColumns, longColumnPrimes, longQuarticPrimePairWeight,
    longQuarticContinuousColumns, Finset.sum_div] using
    centralSwitched_doubleLongColumn_le (center := center) lengthLarge
      thresholdBound firstAbove secondAbove firstOrder secondOrder

private theorem centralSwitched_remainingMass_le [GeneralizedRiemannHypothesis]
    {length firstGate secondGate : ℝ} (minimumLength : 90 ≤ length)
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

private theorem centralSwitched_wideLongColumns_le [GeneralizedRiemannHypothesis] {length center : ℝ}
    (minimumLength : 90 ≤ length) :
    upperSwitchWideRampedAtShort length center ≤ upperSwitchWideContinuousAtShort length center +
      (4 / 27) * centralSwitchedSchoenfeldFee ((31 / 96) * length) * 1.3 := by
  let floor := (31 / 96 : ℝ) * length
  let ceiling := (65 / 192 : ℝ) * length
  let cap := upperSwitchLongCap length
  let gates := longGatePairMeasure floor ceiling floor ceiling
  let fee := (4 / 27) * centralSwitchedSchoenfeldFee floor * 1.3
  let sharp (z : ℝ × ℝ) := longQuarticSharpPrimeColumns length center z.1 cap z.2 cap
  let continuous (z : ℝ × ℝ) := longQuarticContinuousColumns length center z.1 cap z.2 cap
  have lengthLarge : 25 / 12 < length := by linarith
  have order : floor < ceiling := by dsimp [floor, ceiling]; linarith
  have threshold : 26 ≤ floor := by dsimp [floor]; linarith
  have excessNonnegative : 0 ≤ centralSwitchedSchoenfeldFee floor :=
    centralSwitchedSchoenfeldFee_nonneg (by dsimp [floor]; linarith)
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
    have replacement := centralSwitched_sharpLongColumns_le (center := center)
      lengthLarge threshold member.1.1.le member.2.1.le (member.1.2.trans capAbove) (member.2.2.trans capAbove)
    have residual := (centralSwitched_remainingMass_le minimumLength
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

theorem centralSwitched_wideRampedPrincipal_le [GeneralizedRiemannHypothesis]
    {length : ℝ} (lengthLower : 90 ≤ length)
    (shortMass : (∑ prime ∈ upperSwitchShortColumnPrimes length, 1 / (prime : ℝ)) ≤ 1.4) :
    upperSwitchWideRampedPrincipal length ≤ upperSwitchWideContinuousPrimePrincipal length +
      centralSwitchedLongRawFee length := by
  let fee := (4 / 27) * centralSwitchedSchoenfeldFee ((31 / 96) * length) * 1.3
  have lengthPositive : 0 < length := by linarith only [lengthLower]
  have chargeNonnegative := centralSwitchedSchoenfeldFee_nonneg (by positivity : 0 ≤ (31 / 96 : ℝ) * length)
  have feeNonnegative : 0 ≤ fee := by dsimp only [fee]; positivity
  have pointwise (prime : ℕ) :
      upperSwitchWideRampedAtShort length (length - log (prime : ℝ)) / prime ≤
        upperSwitchWideContinuousAtShort length (length - log (prime : ℝ)) / prime + (1 / prime) * fee := by
    have comparison := div_le_div_of_nonneg_right
      (centralSwitched_wideLongColumns_le (center := length - log (prime : ℝ)) lengthLower)
      (Nat.cast_nonneg prime : 0 ≤ (prime : ℝ))
    refine comparison.trans_eq ?_
    dsimp only [fee]
    ring
  have summed := Finset.sum_le_sum (s := upperSwitchShortColumnPrimes length) (fun prime _ => pointwise prime)
  rw [Finset.sum_add_distrib, ← Finset.sum_mul] at summed
  unfold upperSwitchWideRampedPrincipal upperSwitchWideContinuousPrimePrincipal
  calc
    _ ≤ (3 * length / 2) * ((∑ prime ∈ upperSwitchShortColumnPrimes length,
        upperSwitchWideContinuousAtShort length (length - log (prime : ℝ)) / (prime : ℝ)) +
          (∑ prime ∈ upperSwitchShortColumnPrimes length, 1 / (prime : ℝ)) * fee) :=
      mul_le_mul_of_nonneg_left summed (by positivity)
    _ ≤ (3 * length / 2) * ((∑ prime ∈ upperSwitchShortColumnPrimes length,
        upperSwitchWideContinuousAtShort length (length - log (prime : ℝ)) / (prime : ℝ)) + 1.4 * fee) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl
        (mul_le_mul_of_nonneg_right shortMass feeNonnegative)) (by positivity)
    _ = _ := by unfold centralSwitchedLongRawFee; dsimp only [fee]; ring


#print axioms centralSwitched_wideRampedPrincipal_le

end

end ChenSections.SectionFour
