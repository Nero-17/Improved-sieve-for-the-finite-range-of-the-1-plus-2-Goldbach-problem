import SprintCentralAbelHighTransport
import SprintCentralAbelHighHarmonic
import SprintTailBaseHighProjection
import SprintTailBaseIntegral

namespace UnifiedSievePilot

open ChenSections ChenSections.MiddleRevised MeasureTheory Real Set
open scoped Classical ENNReal NNReal

noncomputable section

private def centralHighPrimeMeasure (N : ℕ) : Measure ℝ :=
  radialAtomicMeasure (ordinaryPrunedHighMarkIndices N) (centralMarkedLogCoordinate N)
    (fun prime => Real.toNNReal (1 / (2 * ((prime : ℝ) - 1))))

private theorem centralHighMark_support {N prime : ℕ} (member : prime ∈ ordinaryPrunedHighMarkIndices N) :
    prime.Prime ∧ exp ((21 / 80) * log (N : ℝ)) < (prime : ℝ) ∧
      (prime : ℝ) ≤ exp ((65 / 192) * log (N : ℝ)) := by
  obtain ⟨physical, lower⟩ := Finset.mem_filter.mp member
  obtain ⟨_, primeProperty, _, upper⟩ := Finset.mem_filter.mp physical
  exact ⟨primeProperty, lt_of_not_ge lower, upper⟩

private theorem centralHighMark_log_support {N prime : ℕ} (lengthPositive : 0 < log (N : ℝ))
    (member : prime ∈ ordinaryPrunedHighMarkIndices N) :
    centralMarkedLogCoordinate N prime ∈ Ioc (21 / 80 : ℝ) (65 / 192) := by
  obtain ⟨property, above, below⟩ := centralHighMark_support member
  have pPositive : (0 : ℝ) < prime := by exact_mod_cast property.pos
  unfold centralMarkedLogCoordinate
  exact ⟨(lt_div_iff₀ lengthPositive).2 (by simpa using log_lt_log (exp_pos _) above),
    (div_le_iff₀ lengthPositive).2 (by simpa using log_le_log pPositive below)⟩

private theorem centralHighMark_weight_nonneg {prime : ℕ} (property : prime.Prime) :
    0 ≤ (1 : ℝ) / (2 * ((prime : ℝ) - 1)) := by
  have lower : (2 : ℝ) ≤ prime := by exact_mod_cast property.two_le
  exact div_nonneg zero_le_one (mul_nonneg (by norm_num) (by linarith only [lower]))

private theorem centralHighPrimeMeasure_real (N : ℕ) (range : Set ℝ) :
    (centralHighPrimeMeasure N).real range =
      ∑ prime ∈ (ordinaryPrunedHighMarkIndices N).filter
        (fun prime => centralMarkedLogCoordinate N prime ∈ range), 1 / (2 * ((prime : ℝ) - 1)) := by
  rw [centralHighPrimeMeasure, radialAtomicMeasure_real]
  apply Finset.sum_congr rfl
  intro prime member
  have support := (centralHighMark_support (Finset.mem_filter.mp member).1).1
  exact Real.coe_toNNReal _ (centralHighMark_weight_nonneg support)

private theorem centralHighPrimeMeasure_open_le {N : ℕ} (lengthPositive : 0 < log (N : ℝ))
    (left right : ℝ) : (centralHighPrimeMeasure N).real (Ioc left right) ≤
      centralOpenReciprocalMass (exp (left * log (N : ℝ))) (exp (right * log (N : ℝ))) := by
  rw [centralHighPrimeMeasure_real, centralOpenReciprocalMass]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro prime member
    simp only [Finset.mem_filter] at member
    obtain ⟨physical, coordinate⟩ := member
    have property := (centralHighMark_support physical).1
    have primePositive : (0 : ℝ) < prime := by exact_mod_cast property.pos
    change left < log (prime : ℝ) / log (N : ℝ) ∧ log (prime : ℝ) / log (N : ℝ) ≤ right at coordinate
    have low := (lt_log_iff_exp_lt primePositive).1 ((lt_div_iff₀ lengthPositive).1 coordinate.1)
    have high := (log_le_iff_le_exp primePositive).1 ((div_le_iff₀ lengthPositive).1 coordinate.2)
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr
      ⟨(Nat.floor_lt (exp_pos _).le).2 low, (Nat.le_floor_iff (exp_pos _).le).2 high⟩, property⟩
  · intro prime member _
    exact centralHighMark_weight_nonneg (Finset.mem_filter.mp member).2

private theorem centralHighPrimeMeasure_closed_le {N : ℕ} (lengthPositive : 0 < log (N : ℝ))
    (left right : ℝ) : (centralHighPrimeMeasure N).real (Icc left right) ≤
      centralClosedReciprocalMass (exp (left * log (N : ℝ))) (exp (right * log (N : ℝ))) := by
  rw [centralHighPrimeMeasure_real, centralClosedReciprocalMass]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro prime member
    simp only [Finset.mem_filter] at member
    obtain ⟨physical, coordinate⟩ := member
    have property := (centralHighMark_support physical).1
    have primePositive : (0 : ℝ) < prime := by exact_mod_cast property.pos
    change left ≤ log (prime : ℝ) / log (N : ℝ) ∧ log (prime : ℝ) / log (N : ℝ) ≤ right at coordinate
    have low := (le_log_iff_exp_le primePositive).1 ((le_div_iff₀ lengthPositive).1 coordinate.1)
    have high := (log_le_iff_le_exp primePositive).1 ((div_le_iff₀ lengthPositive).1 coordinate.2)
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨Nat.ceil_le.mpr low, (Nat.le_floor_iff (exp_pos _).le).2 high⟩, property⟩
  · intro prime member _
    exact centralHighMark_weight_nonneg (Finset.mem_filter.mp member).2

private def centralHighHalfFee (length : ℝ) : ℝ :=
  (2 * (0.13 * ((21 / 80) * length) * exp (-((21 / 80) * length) / 2)) +
    1 / (exp ((21 / 80) * length) - 1)) / 2

private theorem centralHighPrimeMeasure_intervals [GeneralizedRiemannHypothesis]
    {N : ℕ} (lower : 90 ≤ log (N : ℝ)) :
    (∀ {left right : ℝ}, left ∈ Icc (21 / 80) (65 / 192) → right ∈ Icc left (65 / 192) →
      (centralHighPrimeMeasure N).real (Ioc left right) ≤
        centralMarkedContinuousMeasure.real (Ioc left right) + centralHighHalfFee (log (N : ℝ))) ∧
    (∀ {left right : ℝ}, left ∈ Ioc (21 / 80) (65 / 192) → right ∈ Icc left (65 / 192) →
      (centralHighPrimeMeasure N).real (Icc left right) ≤
        centralMarkedContinuousMeasure.real (Icc left right) + centralHighHalfFee (log (N : ℝ))) := by
  let length := log (N : ℝ)
  have positive : 0 < length := by linarith only [lower]
  have cutoffLarge : 1 < exp ((21 / 80) * length) := one_lt_exp_iff.mpr (by positivity)
  have harmonic (right start : ℝ) (member : start ∈ Icc (exp ((21 / 80) * length)) (exp (right * length))) :
      reciprocalPrimeMass start (exp (right * length)) ≤ log (log (exp (right * length))) - log (log start) +
        2 * (0.13 * ((21 / 80) * length) * exp (-((21 / 80) * length) / 2)) := by
    have startPositive := (exp_pos _).trans_le member.1
    have fromCutoff := (le_log_iff_exp_le startPositive).2 member.1
    have beforeRight := (log_le_iff_le_exp startPositive).2 member.2
    have compared := centralHarmonic_high_interval_le lower fromCutoff beforeRight
    rw [exp_log startPositive] at compared
    rwa [log_exp]
  have convertLog (left right : ℝ) (leftPositive : 0 < left) (ordered : left ≤ right) :
      log (log (exp (right * length))) - log (log (exp (left * length))) = log right - log left := by
    rw [log_exp, log_exp, log_mul (leftPositive.trans_le ordered).ne' positive.ne',
      log_mul leftPositive.ne' positive.ne']
    ring
  constructor
  · intro left right leftIn rightIn
    have leftPositive := (by norm_num : (0 : ℝ) < 21 / 80).trans_le leftIn.1
    have leftOrder := exp_le_exp.mpr (mul_le_mul_of_nonneg_right leftIn.1 positive.le)
    have rightOrder := exp_le_exp.mpr (mul_le_mul_of_nonneg_right rightIn.1 positive.le)
    have mass := (centralHighPrimeMeasure_open_le (N := N) positive left right).trans
      (centralOpenReciprocalMass_le cutoffLarge leftOrder rightOrder (harmonic right _ ⟨leftOrder, rightOrder⟩))
    unfold centralHighHalfFee
    rw [convertLog left right leftPositive rightIn.1] at mass
    rwa [centralMarkedContinuousMeasure_real_Ioc leftPositive rightIn.1]
  · intro left right leftIn rightIn
    have leftPositive := (by norm_num : (0 : ℝ) < 21 / 80).trans leftIn.1
    have leftOrder := exp_lt_exp.mpr (mul_lt_mul_of_pos_right leftIn.1 positive)
    have rightOrder := exp_le_exp.mpr (mul_le_mul_of_nonneg_right rightIn.1 positive.le)
    have mass := (centralHighPrimeMeasure_closed_le (N := N) positive left right).trans
      (centralClosedReciprocalMass_le cutoffLarge leftOrder rightOrder (harmonic right))
    unfold centralHighHalfFee
    rw [convertLog left right leftPositive rightIn.1] at mass
    rwa [centralMarkedContinuousMeasure_real_Icc leftPositive rightIn.1]

/-- The actual high-mark reciprocal kernel at the given Selberg level. -/
def centralHighMarkKernelAt (level length : ℝ) (q : ℕ) : ℝ :=
  (1 - revisedUpperLongWeight length q) /
    (((q : ℝ) - 1) * (level - log (q : ℝ) / length))

/-- The two continuous high-mark integrals for the Selberg level. -/
def centralHighAbelPrincipalAt (level : ℝ) : ℝ :=
  (1.78108 * (3 / 32)) *
    ((∫ x in (21 / 80 : ℝ)..(31 / 96 : ℝ), 1 / (x * (level - x))) +
      ∫ x in (31 / 96 : ℝ)..(65 / 192 : ℝ),
        ((65 / 192 - x) / (65 / 192 - 31 / 96)) / (x * (level - x)))

private theorem centralHighMark_kernel_eq {level length : ℝ} {prime : ℕ}
    (upper : log (prime : ℝ) / length ≤ 65 / 192) :
    centralHighAbelWeightAt level (log (prime : ℝ) / length) / ((prime : ℝ) - 1) =
      centralHighMarkKernelAt level length prime := by
  unfold centralHighMarkKernelAt revisedUpperLongWeight longColumnLowerRamp
  rcases le_or_gt (log (prime : ℝ) / length) (31 / 96) with flat | ramp
  · rw [centralHighAbelWeightAt_on_flat flat,
      max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr flat) (by norm_num)),
      min_eq_right zero_le_one]
    simp only [sub_zero, div_div, mul_comm]
  · have nonnegative : 0 ≤ (log (prime : ℝ) / length - 31 / 96) / (65 / 192 - 31 / 96) :=
      div_nonneg (sub_nonneg.mpr ramp.le) (by norm_num)
    have atMostOne : (log (prime : ℝ) / length - 31 / 96) / (65 / 192 - 31 / 96) ≤ 1 :=
      (div_le_one (by norm_num)).2 (by linarith only [upper])
    rw [centralHighAbelWeightAt_on_ramp ramp.le, max_eq_right nonnegative, min_eq_right atMostOne]
    have complement : 1 - (log (prime : ℝ) / length - 31 / 96) / (65 / 192 - 31 / 96) =
        (65 / 192 - log (prime : ℝ) / length) / (65 / 192 - 31 / 96) := by ring
    rw [complement, div_div, mul_comm (level - log (prime : ℝ) / length)]

private theorem centralHighAbel_continuous_eq {level : ℝ} (levelLower : 0.4838 ≤ level) :
    (1.78108 * (3 / 32)) * (2 * (∫ x in Ioc (21 / 80 : ℝ) (65 / 192),
        centralHighAbelWeightAt level x ∂centralMarkedContinuousMeasure)) = centralHighAbelPrincipalAt level := by
  rw [centralMarkedContinuousMeasure, Measure.restrict_smul, integral_smul_measure, smul_eq_mul,
    integral_radialReciprocalMeasure _ measurableSet_Ioc
      (fun _ member => (by norm_num : (0 : ℝ) < 21 / 80).trans member.1)]
  norm_num
  rw [← intervalIntegral.integral_of_le (by norm_num : (21 / 80 : ℝ) ≤ 65 / 192)]
  have integrable {left right : ℝ} (leftAbove : 21 / 80 ≤ left) (rightBelow : right ≤ 65 / 192)
      (order : left ≤ right) : IntervalIntegrable (fun x => centralHighAbelWeightAt level x / x) volume left right := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le order]
    apply ContinuousOn.integrableOn_Icc
    have numerator : Continuous (fun x : ℝ => min 1 ((65 / 192 - x) / (65 / 192 - 31 / 96))) := by fun_prop
    have denominator : Continuous (fun x : ℝ => ((level - x) * x)) := by fun_prop
    have quotient := numerator.continuousOn.div (s := Icc left right) denominator.continuousOn
      (fun x member => mul_ne_zero (by linarith only [member.2, rightBelow, levelLower])
        (by linarith only [member.1, leftAbove]))
    apply quotient.congr
    intro x _
    unfold centralHighAbelWeightAt
    change min 1 ((65 / 192 - x) / (65 / 192 - 31 / 96)) / (level - x) / x =
      min 1 ((65 / 192 - x) / (65 / 192 - 31 / 96)) / ((level - x) * x)
    rw [div_div]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (integrable (left := 21 / 80) (right := 31 / 96) (by norm_num) (by norm_num) (by norm_num))
    (integrable (left := 31 / 96) (right := 65 / 192) (by norm_num) (by norm_num) (by norm_num))]
  have flat : (∫ x in (21 / 80 : ℝ)..(31 / 96 : ℝ), centralHighAbelWeightAt level x / x) =
      ∫ x in (21 / 80 : ℝ)..(31 / 96 : ℝ), 1 / (x * (level - x)) := by
    apply intervalIntegral.integral_congr
    intro x member
    rw [uIcc_of_le (by norm_num : (21 / 80 : ℝ) ≤ 31 / 96)] at member
    change centralHighAbelWeightAt level x / x = 1 / (x * (level - x))
    rw [centralHighAbelWeightAt_on_flat member.2, div_div, mul_comm]
  have ramp : (∫ x in (31 / 96 : ℝ)..(65 / 192 : ℝ), centralHighAbelWeightAt level x / x) =
      ∫ x in (31 / 96 : ℝ)..(65 / 192 : ℝ),
        ((65 / 192 - x) / (65 / 192 - 31 / 96)) / (x * (level - x)) := by
    apply intervalIntegral.integral_congr
    intro x member
    rw [uIcc_of_le (by norm_num : (31 / 96 : ℝ) ≤ 65 / 192)] at member
    change centralHighAbelWeightAt level x / x =
      ((65 / 192 - x) / (65 / 192 - 31 / 96)) / (x * (level - x))
    rw [centralHighAbelWeightAt_on_ramp member.1, div_div, mul_comm]
  rw [flat, ramp]
  unfold centralHighAbelPrincipalAt
  ring

/-- Actual outer high mark prime sum with the proved high endpoint error. -/
theorem centralHighMark_weightedReciprocals_at_level [GeneralizedRiemannHypothesis] {N : ℕ} {level : ℝ}
    (levelLower : 0.4838 ≤ level) (lower : 90 ≤ log (N : ℝ)) :
    (1.78108 * (3 / 32)) * (∑ prime ∈ ordinaryPrunedHighMarkIndices N,
        centralHighMarkKernelAt level (log (N : ℝ)) prime) ≤
      centralHighAbelPrincipalAt level +
        (1.78108 * (3 / 32) / (level - 65 / 192)) *
          (2 * (0.13 * ((21 / 80) * log (N : ℝ)) * exp (-((21 / 80) * log (N : ℝ)) / 2)) +
            (exp ((21 / 80) * log (N : ℝ)) - 1)⁻¹) := by
  have positive : 0 < log (N : ℝ) := by linarith only [lower]
  have finitePrime : centralHighPrimeMeasure N (Ioc (21 / 80 : ℝ) (65 / 192)) ≠ ⊤ :=
    radialAtomicMeasure_ne_top _ _ _ _
  have continuousFinite : centralMarkedContinuousMeasure (Ioc (21 / 80 : ℝ) (65 / 192)) ≠ ⊤ := by
    have finite := ((measure_mono Set.Ioc_subset_Icc_self).trans_lt
      (radialReciprocalMeasure_Icc_ne_top (right := (65 / 192 : ℝ))
        (by norm_num : (0 : ℝ) < 21 / 80)).lt_top).ne
    rw [centralMarkedContinuousMeasure, smul_apply, smul_eq_mul]
    exact ENNReal.mul_ne_top (by norm_num) finite
  have nonnegative : 0 ≤ centralHighHalfFee (log (N : ℝ)) := by
    unfold centralHighHalfFee
    have denominator : 0 < exp ((21 / 80) * log (N : ℝ)) - 1 :=
      sub_pos.mpr (one_lt_exp_iff.mpr (by positivity))
    positivity
  obtain ⟨openInterval, closedInterval⟩ := centralHighPrimeMeasure_intervals lower
  have compared := centralHighAbel_marked_integral_at_level_le levelLower finitePrime continuousFinite nonnegative
    openInterval closedInterval
  have discrete :
      (∫ x in Ioc (21 / 80 : ℝ) (65 / 192), centralHighAbelWeightAt level x ∂centralHighPrimeMeasure N) =
        (∑ prime ∈ ordinaryPrunedHighMarkIndices N, centralHighMarkKernelAt level (log (N : ℝ)) prime) / 2 := by
    rw [centralHighPrimeMeasure, integral_radialAtomicMeasure _ _ _ _ measurableSet_Ioc, Finset.sum_filter, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro prime member
    have coordinate := centralHighMark_log_support positive member
    rw [if_pos coordinate, Real.coe_toNNReal _ (centralHighMark_weight_nonneg (centralHighMark_support member).1)]
    have identity := centralHighMark_kernel_eq (level := level) coordinate.2
    unfold centralMarkedLogCoordinate
    rw [← identity]
    simp only [div_eq_mul_inv, mul_inv_rev, one_mul]
    ring
  rw [discrete] at compared
  have scaled := mul_le_mul_of_nonneg_left compared (show (0 : ℝ) ≤ 2 * (1.78108 * (3 / 32)) by norm_num)
  unfold centralHighHalfFee at scaled
  simp only [div_eq_mul_inv] at scaled ⊢
  nlinarith only [scaled, centralHighAbel_continuous_eq levelLower]

/-- Actual outer high mark prime sum with the proved high endpoint error. -/
theorem centralHighMark_weightedReciprocals [GeneralizedRiemannHypothesis] {N : ℕ}
    (lower : 90 ≤ log (N : ℝ)) :
    (1.78108 * (3 / 32)) * (∑ prime ∈ ordinaryPrunedHighMarkIndices N,
        sprintTailHighMarkKernel (log (N : ℝ)) prime) ≤
      sprintTailHighMarkPrincipal +
        (1.78108 * (3 / 32) / (0.4838 - 65 / 192)) *
          (2 * (0.13 * ((21 / 80) * log (N : ℝ)) * exp (-((21 / 80) * log (N : ℝ)) / 2)) +
            (exp ((21 / 80) * log (N : ℝ)) - 1)⁻¹) := by
  have compared := centralHighMark_weightedReciprocals_at_level (N := N) (show (0.4838 : ℝ) ≤ 0.4838 from le_rfl) lower
  rw [sprintTailHighMarkPrincipal_eq_actualIntegrals]
  exact compared

#print axioms centralHighMark_weightedReciprocals

end
end UnifiedSievePilot
