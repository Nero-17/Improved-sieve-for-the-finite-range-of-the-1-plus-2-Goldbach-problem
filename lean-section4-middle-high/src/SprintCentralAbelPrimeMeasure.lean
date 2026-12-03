import SprintCentralAbelTransport
import PilotMarkedLowRefund
import SwitchedRadialAbelAtoms

namespace UnifiedSievePilot

open MeasureTheory Set Real Finset
open scoped Classical ENNReal NNReal

noncomputable section

def centralMarkedLogCoordinate (N prime : ℕ) : ℝ :=
  log (prime : ℝ) / log (N : ℝ)

/-- Every candidate mark in the low interval has its full reciprocal weight.
The common refund for primes dividing the even integer is accounted separately. -/
def centralMarkedPrimeMeasure (N : ℕ) : Measure ℝ :=
  radialAtomicMeasure (ordinaryPrunedLowMarkIndices N) (centralMarkedLogCoordinate N)
    (fun prime => Real.toNNReal (1 / (2 * ((prime : ℝ) - 1))))

def centralMarkedContinuousMeasure : Measure ℝ :=
  (1 / 2 : ℝ≥0∞) • radialReciprocalMeasure

private theorem centralMarkedWeight_coe {prime : ℕ} (primePositive : prime.Prime) :
    (Real.toNNReal (1 / (2 * ((prime : ℝ) - 1))) : ℝ) =
      1 / (2 * ((prime : ℝ) - 1)) := by
  have primeLower : (2 : ℝ) ≤ prime := by exact_mod_cast primePositive.two_le
  exact Real.coe_toNNReal _
    (div_nonneg zero_le_one (mul_nonneg (by norm_num) (by linarith only [primeLower])))

theorem centralMarkedLogCoordinate_mem {N prime : ℕ} (lengthPositive : 0 < log (N : ℝ))
    (membership : prime ∈ ordinaryPrunedLowMarkIndices N) :
    centralMarkedLogCoordinate N prime ∈ Ioc (3 / 32 : ℝ) (21 / 80) := by
  obtain ⟨primePositive, above, below⟩ := pilotPrunedLowMark_support membership
  have numberPositive : 0 < (prime : ℝ) := by exact_mod_cast primePositive.pos
  unfold centralMarkedLogCoordinate
  exact ⟨(lt_div_iff₀ lengthPositive).2 (by simpa using Real.log_lt_log (exp_pos _) above),
    (div_le_iff₀ lengthPositive).2 (by simpa using Real.log_le_log numberPositive below)⟩

theorem centralMarkedPrimeMeasure_integral {N : ℕ} (lengthPositive : 0 < log (N : ℝ))
    (weight : ℝ → ℝ) :
    (∫ mark in Ioc (3 / 32 : ℝ) (21 / 80), weight mark ∂centralMarkedPrimeMeasure N) =
      ∑ prime ∈ ordinaryPrunedLowMarkIndices N,
        weight (centralMarkedLogCoordinate N prime) / (2 * ((prime : ℝ) - 1)) := by
  rw [centralMarkedPrimeMeasure, integral_radialAtomicMeasure _ _ _ _ measurableSet_Ioc,
    Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro prime membership
  rw [if_pos (centralMarkedLogCoordinate_mem lengthPositive membership),
    centralMarkedWeight_coe (pilotPrunedLowMark_support membership).1]
  ring

theorem centralMarkedPrimeMeasure_real (N : ℕ) (range : Set ℝ) :
    (centralMarkedPrimeMeasure N).real range =
      ∑ prime ∈ (ordinaryPrunedLowMarkIndices N).filter
          (fun prime => centralMarkedLogCoordinate N prime ∈ range),
        1 / (2 * ((prime : ℝ) - 1)) := by
  rw [centralMarkedPrimeMeasure, radialAtomicMeasure_real]
  exact Finset.sum_congr rfl fun _ membership =>
    centralMarkedWeight_coe (pilotPrunedLowMark_support (Finset.mem_filter.mp membership).1).1

theorem centralMarkedContinuousMeasure_real_Ioc {left right : ℝ}
    (positive : 0 < left) (ordered : left ≤ right) :
    centralMarkedContinuousMeasure.real (Ioc left right) = (log right - log left) / 2 := by
  rw [centralMarkedContinuousMeasure, Measure.real, smul_apply, smul_eq_mul,
    ENNReal.toReal_mul]
  change (1 / 2 : ℝ≥0∞).toReal * radialReciprocalMeasure.real (Ioc left right) = _
  rw [radialReciprocalMeasure_real_Ioc positive ordered]
  norm_num
  ring

theorem centralMarkedContinuousMeasure_real_Icc {left right : ℝ}
    (positive : 0 < left) (ordered : left ≤ right) :
    centralMarkedContinuousMeasure.real (Icc left right) = (log right - log left) / 2 := by
  rw [centralMarkedContinuousMeasure, Measure.real, smul_apply, smul_eq_mul,
    ENNReal.toReal_mul]
  change (1 / 2 : ℝ≥0∞).toReal * radialReciprocalMeasure.real (Icc left right) = _
  rw [radialReciprocalMeasure_real_Icc positive ordered]
  norm_num
  ring

theorem centralMarkedContinuousMeasure_integral (weight : ℝ → ℝ) :
    (∫ mark in Ioc (3 / 32 : ℝ) (21 / 80), weight mark ∂centralMarkedContinuousMeasure) =
      ∫ mark in Ioc (3 / 32 : ℝ) (21 / 80), weight mark / (2 * mark) := by
  rw [centralMarkedContinuousMeasure, Measure.restrict_smul, integral_smul_measure, smul_eq_mul,
    integral_radialReciprocalMeasure _ measurableSet_Ioc
      (fun _ membership => (by norm_num : (0 : ℝ) < 3 / 32).trans membership.1)]
  norm_num
  rw [← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro mark _
  ring

/-- Apply the outer Abel estimate to the physical list of low marks. The
price assumptions have unit `1/(2*(p-1))` and logarithmic mark endpoints. -/
theorem centralMarkedPrimeMeasure_weighted_upper {N : ℕ}
    (lengthPositive : 0 < log (N : ℝ)) {weight : ℝ → ℝ} {totalError suffixError : ℝ}
    (measurable : Measurable weight)
    (increasing : MonotoneOn weight (Icc (3 / 32 : ℝ) (21 / 80)))
    (nonnegative : 0 ≤ weight (3 / 32)) (suffixNonnegative : 0 ≤ suffixError)
    (total : (centralMarkedPrimeMeasure N).real (Ioc (3 / 32 : ℝ) (21 / 80)) -
      centralMarkedContinuousMeasure.real (Ioc (3 / 32 : ℝ) (21 / 80)) ≤ totalError)
    (openSuffix : ∀ start ∈ Icc (3 / 32 : ℝ) (21 / 80),
      (centralMarkedPrimeMeasure N).real (Ioc start (21 / 80)) ≤
        centralMarkedContinuousMeasure.real (Ioc start (21 / 80)) + suffixError)
    (closedSuffix : ∀ start ∈ Ioc (3 / 32 : ℝ) (21 / 80),
      (centralMarkedPrimeMeasure N).real (Icc start (21 / 80)) ≤
        centralMarkedContinuousMeasure.real (Icc start (21 / 80)) + suffixError) :
    (∑ prime ∈ ordinaryPrunedLowMarkIndices N,
        weight (centralMarkedLogCoordinate N prime) / (2 * ((prime : ℝ) - 1))) ≤
      (∫ mark in Ioc (3 / 32 : ℝ) (21 / 80), weight mark / (2 * mark)) +
        (weight (3 / 32) * totalError + (weight (21 / 80) - weight (3 / 32)) * suffixError) := by
  have finitePrime : centralMarkedPrimeMeasure N (Ioc (3 / 32 : ℝ) (21 / 80)) ≠ ⊤ :=
    radialAtomicMeasure_ne_top _ _ _ _
  have finiteReciprocal : radialReciprocalMeasure (Ioc (3 / 32 : ℝ) (21 / 80)) ≠ ⊤ :=
    ((measure_mono Set.Ioc_subset_Icc_self).trans_lt
      (radialReciprocalMeasure_Icc_ne_top (right := (21 / 80 : ℝ))
        (by norm_num : (0 : ℝ) < 3 / 32)).lt_top).ne
  have finiteContinuous : centralMarkedContinuousMeasure (Ioc (3 / 32 : ℝ) (21 / 80)) ≠ ⊤ := by
    rw [centralMarkedContinuousMeasure, smul_apply, smul_eq_mul]
    exact ENNReal.mul_ne_top (by norm_num) finiteReciprocal
  have comparison := centralAbel_marked_integral_le (by norm_num)
    finitePrime finiteContinuous measurable increasing nonnegative suffixNonnegative
    total openSuffix closedSuffix
  rw [centralMarkedPrimeMeasure_integral lengthPositive, centralMarkedContinuousMeasure_integral,
    sub_le_iff_le_add] at comparison
  simpa only [add_comm] using comparison

#print axioms centralMarkedPrimeMeasure_integral
#print axioms centralMarkedPrimeMeasure_real
#print axioms centralMarkedContinuousMeasure_integral
#print axioms centralMarkedPrimeMeasure_weighted_upper

end

end UnifiedSievePilot
