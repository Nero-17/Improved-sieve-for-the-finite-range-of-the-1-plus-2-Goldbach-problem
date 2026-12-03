import SwitchedLongSupport
import SwitchedGateScale

namespace UnifiedSievePilot

open Real Set MeasureTheory

noncomputable section

/-- The prime ramps are exactly the independent gate average, so the signed
column payment uses the average of the two window errors. -/
theorem switchedPilot_rampedLongColumns_le {firstError secondError : ℝ}
    (primeDiscrepancy : SwitchedLongPrimeWindowBounds firstError secondError)
    {length short cap : ℝ}
    (lengthLower : 46.43 ≤ length) (lengthUpper : length ≤ 46.67)
    (shortLower : (3 / 32) * 46.43 ≤ short)
    (capBound : (65 / 192 : ℝ) * length ≤ cap)
    (cover : length - short ≤ cap + (31 / 96 : ℝ) * length) :
    pilotLongRampedPrimeColumns length (length - short)
        ((31 / 96) * length) ((65 / 192) * length) cap
        ((31 / 96) * length) ((65 / 192) * length) cap ≤
      switchedRadialLongGateMean length (length - short) cap +
        (4 / 27) * (2 * ((firstError + secondError) / 2) * switchedLongCompanion short +
          ((firstError + secondError) / 2) ^ 2) := by
  let left : ℝ := 31 / 96
  let right : ℝ := 65 / 192
  let lower := left * length
  let upper := right * length
  let absolute := pilotLongGatePairMeasure lower upper lower upper
  let relative := pilotLongGatePairMeasure left right left right
  let continuousColumns (z : ℝ × ℝ) :=
    switchedLongContinuousColumns length (length - short) z.1 cap z.2 cap
  let sharpColumns (z : ℝ × ℝ) :=
    pilotLongSharpPrimeColumns length (length - short) z.1 cap z.2 cap
  let step := pilotLongTwoGateStep lower upper firstError secondError
  let payment (z : ℝ × ℝ) :=
    (4 / 27) * ((step z.1 + step z.2) * switchedLongCompanion short + step z.1 * step z.2)
  let mean := (firstError + secondError) / 2
  have lengthPos : 0 < length := by linarith only [lengthLower]
  have lengthLarge : 25 / 12 < length := by linarith only [lengthLower]
  have relativeOrder : left < right := by norm_num [left, right]
  have ordered : lower < upper := mul_lt_mul_of_pos_right relativeOrder lengthPos
  obtain ⟨sharpIntegrable, sharpMean⟩ := pilotLongRampedPrimeColumns_gateAverage
    (center := length - short) (firstUpper := cap) (secondUpper := cap) lengthLarge ordered ordered
  obtain ⟨paymentIntegrable, paymentMean⟩ := pilotLongTwoGateStep_average
    (firstError := firstError) (secondError := secondError) ordered (switchedLongCompanion short)
  obtain ⟨scaleIntegrable, scaleIntegral⟩ := pilotLongPair_scale lengthPos left right continuousColumns
  have openEq : (volume : Measure ℝ).restrict (Ioc left right) = volume.restrict (Icc left right) :=
    Measure.restrict_congr_set Ioc_ae_eq_Icc
  have measureEq : relative =
      ((volume : Measure ℝ).restrict (Icc left right)).prod (volume.restrict (Icc left right)) := by
    unfold relative pilotLongGatePairMeasure
    rw [openEq]
  have relativeIntegrable := switchedRadialLongGateMean_integrable lengthLower lengthUpper shortLower capBound cover
  change Integrable (fun z : ℝ × ℝ => continuousColumns (z.1 * length, z.2 * length))
    (((volume : Measure ℝ).restrict (Icc left right)).prod (volume.restrict (Icc left right)))
    at relativeIntegrable
  rw [← measureEq] at relativeIntegrable
  have continuousIntegrable : Integrable continuousColumns absolute := scaleIntegrable.mpr relativeIntegrable
  have support : ∀ᵐ z ∂absolute, z ∈ Ioc lower upper ×ˢ Ioc lower upper := by
    unfold absolute pilotLongGatePairMeasure
    rw [Measure.prod_restrict]
    exact ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)
  have comparison := integral_mono_ae (μ := absolute) sharpIntegrable
    (continuousIntegrable.add paymentIntegrable) (support.mono fun z member => by
      obtain ⟨firstIn, secondIn⟩ := member
      exact switchedPilot_sharpLongColumns_supported_le primeDiscrepancy
        lengthLower lengthUpper shortLower firstIn.1.le secondIn.1.le
        (firstIn.2.trans capBound) (secondIn.2.trans capBound) (by linarith only [cover]))
  change (∫ z, sharpColumns z ∂absolute) ≤ ∫ z, continuousColumns z + payment z ∂absolute at comparison
  rw [integral_add continuousIntegrable paymentIntegrable] at comparison
  change (∫ z, payment z ∂absolute) =
    (upper - lower) ^ 2 * ((4 / 27) * (2 * mean * switchedLongCompanion short + mean ^ 2)) at paymentMean
  change (∫ z, continuousColumns z ∂absolute) =
    length ^ 2 * ∫ z, continuousColumns (z.1 * length, z.2 * length) ∂relative at scaleIntegral
  rw [paymentMean, scaleIntegral] at comparison
  change (∫ z, sharpColumns z ∂absolute) / ((upper - lower) * (upper - lower)) =
    pilotLongRampedPrimeColumns length (length - short) lower upper cap lower upper cap at sharpMean
  change pilotLongRampedPrimeColumns length (length - short) lower upper cap lower upper cap ≤ _
  rw [← sharpMean]
  refine (div_le_div_of_nonneg_right comparison (mul_nonneg (sub_nonneg.mpr ordered.le)
    (sub_nonneg.mpr ordered.le))).trans_eq ?_
  rw [show upper - lower = (right - left) * length by dsimp only [lower, upper]; ring]
  unfold switchedRadialLongGateMean
  rw [measureEq]
  change (length ^ 2 * (∫ z, continuousColumns (z.1 * length, z.2 * length)
    ∂(((volume : Measure ℝ).restrict (Icc left right)).prod (volume.restrict (Icc left right)))) +
      ((right - left) * length) ^ 2 *
        (4 / 27 * (2 * mean * switchedLongCompanion short + mean ^ 2))) /
        ((right - left) * length * ((right - left) * length)) =
      (∫ z, continuousColumns (z.1 * length, z.2 * length)
        ∂(((volume : Measure ℝ).restrict (Icc left right)).prod (volume.restrict (Icc left right)))) /
      (right - left) ^ 2 + 4 / 27 * (2 * mean * switchedLongCompanion short + mean ^ 2)
  field_simp [lengthPos.ne', (sub_pos.mpr relativeOrder).ne']

#print axioms switchedPilot_rampedLongColumns_le

end

end UnifiedSievePilot
