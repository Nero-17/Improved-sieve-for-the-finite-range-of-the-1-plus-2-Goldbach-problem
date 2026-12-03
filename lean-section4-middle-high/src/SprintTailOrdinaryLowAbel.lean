import SprintCentralAbelCombinedPrice
import SprintTailLowMarkClassical

namespace UnifiedSievePilot

open Chen.LinearSieve ChenSections Finset MeasureTheory Real Set
open scoped Classical

noncomputable section

private theorem tailClassicalMark_clamp_mem (x : ℝ) :
    max (3 / 32 : ℝ) (min x (21 / 80)) ∈ Icc (3 / 32 : ℝ) (21 / 80) :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩

private theorem tailClassicalMark_clamp_eq {x : ℝ} (member : x ∈ Icc (3 / 32 : ℝ) (21 / 80)) :
    max (3 / 32 : ℝ) (min x (21 / 80)) = x := by
  rw [min_eq_left member.2, max_eq_right member.1]

private theorem tailOrdinaryLowAbel_price {length : ℝ} (large : 90 ≤ length) :
    (2 * 1.78108 * (3 / 32) / (0.475 - 21 / 80)) * centralAbelLowFee length ≤
      sprintTailOrdinaryLowAbel length := by
  have joint := centralAbelLowHigh_le_paper large
  have nonnegative : 0 ≤ ((21 / 80 : ℝ) * length) * exp (-((21 / 80) * length) / 2) :=
    mul_nonneg (by linarith only [large]) (exp_pos _).le
  unfold sprintTailOrdinaryAbel sprintTailOrdinaryHighAbel at joint
  change _ + (1.78108 * (3 / 32) / (0.4838 - 65 / 192)) *
      (2 * (0.13 * ((21 / 80) * length) * exp (-((21 / 80) * length) / 2)) +
        (exp ((21 / 80) * length) - 1)⁻¹) ≤
      sprintTailOrdinaryLowAbel length +
        (1.78108 * (3 / 32) / (0.4838 - 65 / 192)) *
          (2 * (0.12 * ((21 / 80) * length) * exp (-((21 / 80) * length) / 2)) +
            (exp ((21 / 80) * length) - 1)⁻¹) at joint
  nlinarith only [joint, nonnegative]

set_option maxHeartbeats 1800000 in
/-- Apply the suffix comparison to the tail classical sieve coefficient. -/
theorem sprintTailOrdinaryLowAbel_of_suffixes {N : ℕ}
    (positive : 0 < log (N : ℝ)) {fee : ℝ} (feeNonnegative : 0 ≤ fee)
    (openSuffix : ∀ start ∈ Icc (3 / 32 : ℝ) (21 / 80),
      (centralMarkedPrimeMeasure N).real (Ioc start (21 / 80)) ≤
        centralMarkedContinuousMeasure.real (Ioc start (21 / 80)) + fee)
    (closedSuffix : ∀ start ∈ Ioc (3 / 32 : ℝ) (21 / 80),
      (centralMarkedPrimeMeasure N).real (Icc start (21 / 80)) ≤
        centralMarkedContinuousMeasure.real (Icc start (21 / 80)) + fee) :
    (∑ mark ∈ ordinaryPrunedLowMarkIndices N, ordinaryLocalDensity N mark *
        tailClassicalMarkNumerator (log (mark : ℝ) / log (N : ℝ))) / 2 ≤
      (∫ mark in (3 / 32 : ℝ)..(21 / 80), tailClassicalLowMarkDensity mark) +
        (2 * 1.78108 * (3 / 32) / (0.475 - 21 / 80)) * fee := by
  let weight (x : ℝ) := tailClassicalMarkNumerator (max (3 / 32) (min x (21 / 80)))
  have agree {x : ℝ} (member : x ∈ Icc (3 / 32 : ℝ) (21 / 80)) :
      weight x = tailClassicalMarkNumerator x := by
    unfold weight
    rw [tailClassicalMark_clamp_eq member]
  have continuousKernel : ContinuousOn tailClassicalMarkNumerator (Icc (3 / 32 : ℝ) (21 / 80)) := by
    unfold tailClassicalMarkNumerator
    refine continuousOn_upperLinearSieveFunction.comp
      ((continuousOn_const.sub continuousOn_id).div_const (3 / 32)) ?_
    intro x member
    change (1 : ℝ) < (19 / 40 - x) / (3 / 32)
    linarith only [member.2]
  have continuous : Continuous weight := by
    change Continuous (tailClassicalMarkNumerator ∘ fun x : ℝ => max (3 / 32) (min x (21 / 80)))
    exact continuousKernel.comp_continuous (continuous_const.max (continuous_id.min continuous_const))
      tailClassicalMark_clamp_mem
  have increasing : MonotoneOn weight (Icc (3 / 32 : ℝ) (21 / 80)) := by
    intro x xMem y yMem ordered
    rw [agree xMem, agree yMem]
    exact tailClassicalMarkNumerator_monotone xMem yMem ordered
  have left : (3 / 32 : ℝ) ∈ Icc (3 / 32 : ℝ) (21 / 80) := by constructor <;> norm_num
  have right : (21 / 80 : ℝ) ∈ Icc (3 / 32 : ℝ) (21 / 80) := by constructor <;> norm_num
  have total : (centralMarkedPrimeMeasure N).real (Ioc (3 / 32 : ℝ) (21 / 80)) -
      centralMarkedContinuousMeasure.real (Ioc (3 / 32 : ℝ) (21 / 80)) ≤ fee :=
    sub_le_iff_le_add'.mpr (openSuffix _ left)
  have comparison := centralMarkedPrimeMeasure_weighted_upper positive continuous.measurable increasing
    (by rw [agree left]; exact tailClassicalMarkNumerator_nonnegative left)
    feeNonnegative total openSuffix closedSuffix
  have integralAgreement :
      (∫ x in Ioc (3 / 32 : ℝ) (21 / 80), weight x / (2 * x)) =
        ∫ x in (3 / 32 : ℝ)..(21 / 80), tailClassicalLowMarkDensity x := by
    rw [intervalIntegral.integral_of_le (by norm_num)]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro x member
    change weight x / (2 * x) = tailClassicalLowMarkDensity x
    rw [agree ⟨member.1.le, member.2⟩, tailClassicalLowMarkDensity]
  have localDensities : (∑ mark ∈ ordinaryPrunedLowMarkIndices N, ordinaryLocalDensity N mark *
      tailClassicalMarkNumerator (log (mark : ℝ) / log (N : ℝ))) / 2 ≤
      ∑ mark ∈ ordinaryPrunedLowMarkIndices N,
        weight (centralMarkedLogCoordinate N mark) / (2 * ((mark : ℝ) - 1)) := by
    rw [sum_div]
    apply sum_le_sum
    intro mark member
    have coordinate := centralMarkedLogCoordinate_mem positive member
    rw [agree ⟨coordinate.1.le, coordinate.2⟩]
    have prime := (pilotPrunedLowMark_support member).1
    have reciprocalNonnegative : 0 ≤ 1 / ((mark : ℝ) - 1) := by
      have lower : (1 : ℝ) ≤ mark := by exact_mod_cast prime.one_lt.le
      positivity
    have density : ordinaryLocalDensity N mark ≤ 1 / ((mark : ℝ) - 1) := by
      unfold ordinaryLocalDensity rootPrimeDensity
      split <;> first | exact le_rfl | exact reciprocalNonnegative
    have markedNonnegative := tailClassicalMarkNumerator_nonnegative ⟨coordinate.1.le, coordinate.2⟩
    change ordinaryLocalDensity N mark * tailClassicalMarkNumerator (centralMarkedLogCoordinate N mark) / 2 ≤ _
    calc
      _ ≤ (1 / ((mark : ℝ) - 1)) * tailClassicalMarkNumerator (centralMarkedLogCoordinate N mark) / 2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right density markedNonnegative) (by norm_num)
      _ = _ := by
        have lower : (1 : ℝ) < mark := by exact_mod_cast prime.one_lt
        field_simp [(sub_pos.mpr lower).ne'] <;> ring
  have endpoint : weight (21 / 80) ≤ 2 * 1.78108 * (3 / 32) / (0.475 - 21 / 80) := by
    rw [agree right]
    linarith only [tailClassicalMarkNumerator_endpoint right]
  rw [integralAgreement] at comparison
  change _ ≤ _ + (weight (3 / 32) * fee + (weight (21 / 80) - weight (3 / 32)) * fee) at comparison
  have scaled := mul_le_mul_of_nonneg_right endpoint feeNonnegative
  linarith only [localDensities, comparison, scaled, show
    weight (3 / 32) * fee + (weight (21 / 80) - weight (3 / 32)) * fee = weight (21 / 80) * fee by ring]

/-- Actual low marks with the original tail Abel fee. -/
theorem sprintTailOrdinaryLowAbel_actual [GeneralizedRiemannHypothesis] {N : ℕ}
    (large : 90 ≤ log (N : ℝ)) :
    (∑ mark ∈ ordinaryPrunedLowMarkIndices N, ordinaryLocalDensity N mark *
        tailClassicalMarkNumerator (log (mark : ℝ) / log (N : ℝ))) / 2 ≤
      (∫ mark in (3 / 32 : ℝ)..(21 / 80), tailClassicalLowMarkDensity mark) +
        sprintTailOrdinaryLowAbel (log (N : ℝ)) := by
  obtain ⟨openSuffix, closedSuffix⟩ := centralMarkedPrimeMeasure_low_suffixes (N := N) large
  have bound := sprintTailOrdinaryLowAbel_of_suffixes (N := N) (by linarith only [large])
    (centralAbelLowFee_nonneg large) openSuffix closedSuffix
  exact bound.trans (add_le_add_right (tailOrdinaryLowAbel_price large) _)

#print axioms sprintTailOrdinaryLowAbel_actual

end

end UnifiedSievePilot
