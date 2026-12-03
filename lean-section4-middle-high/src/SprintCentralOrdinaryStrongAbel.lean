import SprintCentralOrdinaryRestorationPrice
import SprintCentralAbelHighActual

namespace UnifiedSievePilot

open ChenSections Finset MeasureTheory Real Set
open SprintCentralIntegral

open private centralPrice_exp_lower centralPrice_density_antitone from SprintCentralOrdinaryRestorationPrice

noncomputable section

private theorem centralOrdinaryStrong_integral_le :
    centralHighAbelPrincipalAt (0.485645 : ℝ) ≤ 0.205029 := by
  have first := sprintTail_integral_linear_div (left := 21 / 80) (right := 31 / 96)
    (level := 0.485645) (constant := 1) (slope := 0) (by norm_num) (by norm_num) (by norm_num)
  simp only [zero_mul, add_zero] at first
  have second := sprintTail_integral_linear_div (left := 31 / 96) (right := 65 / 192)
    (level := 0.485645) (constant := (65 / 192) / (65 / 192 - 31 / 96))
    (slope := - (1 / (65 / 192 - 31 / 96))) (by norm_num) (by norm_num) (by norm_num)
  have integrals :
      (∫ x in (31 / 96 : ℝ)..(65 / 192 : ℝ),
        ((65 / 192 - x) / (65 / 192 - 31 / 96)) / (x * (0.485645 - x))) =
        ∫ x in (31 / 96 : ℝ)..(65 / 192 : ℝ),
          (((65 / 192) / (65 / 192 - 31 / 96)) + -(1 / (65 / 192 - 31 / 96)) * x) /
            (x * (0.485645 - x)) := by
    apply intervalIntegral.integral_congr
    intro x _
    ring
  have combine :
      log ((31 / 96 : ℝ) / (21 / 80)) + log ((0.485645 - 21 / 80) / (0.485645 - 31 / 96)) =
      log (6917495 / 4100754) := by
    rw [← log_mul (by norm_num : (31 / 96 : ℝ) / (21 / 80) ≠ 0)
      (by norm_num : (0.485645 - 21 / 80 : ℝ) / (0.485645 - 31 / 96) ≠ 0)]
    congr 1
    norm_num
  have central := (ordinaryRationalLogStep_sound (numerator := 6917495) (denominator := 4100754)
    (by decide) (by decide) 16).2.trans (Rat.cast_le.mpr
      (show (ordinaryRationalLogStep 6917495 4100754 16).2 ≤ 0.5228828506332 by decide +kernel))
  have upper := (ordinaryRationalLogStep_sound (numerator := 65) (denominator := 62)
    (by decide) (by decide) 16).2.trans (Rat.cast_le.mpr
      (show (ordinaryRationalLogStep 65 62 16).2 ≤ 0.0472528848506 by decide +kernel))
  have lower := (Rat.cast_le.mpr
      (show 0.1009468560335 ≤ (ordinaryRationalLogStep 97637 88262 16).1 by decide +kernel)).trans
    (ordinaryRationalLogStep_sound (numerator := 97637) (denominator := 88262)
      (by decide) (by decide) 16).1
  unfold centralHighAbelPrincipalAt
  rw [integrals, second, first, ← mul_add, combine]
  norm_num [div_eq_mul_inv] at central upper lower ⊢
  linarith only [central, upper, lower]

private theorem centralOrdinaryStrong_restoration_le {length : ℝ} (lower : 90 ≤ length) :
    (2 * 1.78108 * (3 / 32) / (0.475 - 21 / 80)) * centralAbelLowFee length +
      (1.78108 * (3 / 32) / (0.485645 - 65 / 192)) *
        (2 * (0.13 * ((21 / 80) * length) * exp (-((21 / 80) * length) / 2)) +
          (exp ((21 / 80) * length) - 1)⁻¹) + 0.306 * exp (-(3 / 32) * length) ≤ 0.000425 := by
  have expShort : (4616.998 : ℝ) ≤ exp (135 / 16) := by
    simpa only [Rat.cast_ofScientific, Rat.cast_div, Rat.cast_ofNat] using
      (centralPrice_exp_lower (argument := 135 / 16) (bound := 4616.998)
        (by norm_num) (by norm_num) (by decide +kernel))
  have expHalfLong : (134928.46 : ℝ) ≤ exp (189 / 16) := by
    simpa only [Rat.cast_ofScientific, Rat.cast_div, Rat.cast_ofNat] using
      (centralPrice_exp_lower (argument := 189 / 16) (bound := 134928.46)
        (by norm_num) (by norm_num) (by decide +kernel))
  have expLong : (18205689644 : ℝ) ≤ exp (189 / 8) := by
    simpa only [Rat.cast_div, Rat.cast_ofNat] using
      (centralPrice_exp_lower (argument := 189 / 8) (bound := 18205689644)
        (by norm_num) (by norm_num) (by decide +kernel))
  have shortBound : (4616.998 : ℝ) ≤ exp ((3 / 32) * length) :=
    expShort.trans (exp_le_exp.mpr (by linarith only [lower]))
  have longBound : (18205689644 : ℝ) ≤ exp ((21 / 80) * length) :=
    expLong.trans (exp_le_exp.mpr (by linarith only [lower]))
  have density : (0.13 : ℝ) * ((21 / 80) * length) * exp (-((21 / 80) * length) / 2) ≤
      0.13 * ((189 / 8) / 134928.46) := by
    rw [show -((21 / 80 : ℝ) * length) / 2 = -((21 / 80) * length / 2) by ring,
      exp_neg, mul_assoc, ← div_eq_mul_inv]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact (centralPrice_density_antitone (by linarith only [lower])).trans
      (div_le_div_of_nonneg_left (by norm_num) (by norm_num) expHalfLong)
  have shortInverse : (exp ((3 / 32) * length) - 1)⁻¹ ≤ (4616.998 - 1 : ℝ)⁻¹ :=
    inv_anti₀ (by norm_num) (sub_le_sub_right shortBound 1)
  have longInverse : (exp ((21 / 80) * length) - 1)⁻¹ ≤ (18205689644 - 1 : ℝ)⁻¹ :=
    inv_anti₀ (by norm_num) (sub_le_sub_right longBound 1)
  have restoration : 0.306 * exp (-(3 / 32) * length) ≤ 0.306 / (4616.998 : ℝ) := by
    rw [show -(3 / 32 : ℝ) * length = -((3 / 32) * length) by ring,
      exp_neg, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) shortBound
  unfold centralAbelLowFee
  norm_num [div_eq_mul_inv] at density shortInverse longInverse restoration ⊢
  linarith only [density, shortInverse, longInverse, restoration]

/-- At the stronger square level, the true low and high marked principal
sums together with terminal restoration save the price needed at (90≤L≤108). -/
theorem centralOrdinaryStrong_marked_restoration [GeneralizedRiemannHypothesis] {N : ℕ} {cutoff : ℝ}
    (lower : 90 ≤ log (N : ℝ)) (cutoffPositive : 0 < cutoff) (cutoffAtMostOne : cutoff ≤ 1) :
    (∑ prime ∈ ordinaryPrunedLowMarkIndices N,
        centralRosserMarkedNumerator cutoff (centralMarkedLogCoordinate N prime) /
          (2 * ((prime : ℝ) - 1))) +
      (1.78108 * (3 / 32)) * (∑ prime ∈ ordinaryPrunedHighMarkIndices N,
        centralHighMarkKernelAt (0.485645 : ℝ) (log (N : ℝ)) prime) +
      0.306 * exp (-(3 / 32) * log (N : ℝ)) ≤
      (∫ mark in Icc (3 / 32 : ℝ) (21 / 80), continuousRosserMarkedPayment cutoff mark) +
        0.207559680 - 0.00205567 := by
  have low := centralLowMark_weightedReciprocals lower cutoffPositive cutoffAtMostOne
  have high := centralHighMark_weightedReciprocals_at_level (N := N) (level := 0.485645) (by norm_num) lower
  have priced := centralOrdinaryStrong_restoration_le lower
  linarith only [low, high, priced, centralOrdinaryStrong_integral_le]

/-- The physical high marked payment follows from the actual squarefree
Selberg columns and their weighted reciprocal-prime bound. -/
theorem centralHighMark_at_level_of_columns {N : ℕ} {level : ℝ} (levelLower : 0.4838 ≤ level) (bases : Finset ℕ)
    (lengthPositive : 0 < log (N : ℝ)) {price : ℝ}
    (selberg : ∀ q ∈ ordinaryPrunedHighMarkIndices N,
      ordinaryPrunedSievedColumn N q bases ≤
        (2 * exp eulerMascheroniConstant * (3 / 32) /
          (((q : ℝ) - 1) * (level - log (q : ℝ) / log (N : ℝ)))) * sieveScale N)
    (weightedReciprocals : (1.78108 * (3 / 32)) *
      (∑ q ∈ ordinaryPrunedHighMarkIndices N,
        centralHighMarkKernelAt level (log (N : ℝ)) q) ≤ price) :
    ordinaryPrunedHighMarkPayment N bases ≤ price * sieveScale N := by
  let length := log (N : ℝ)
  let marks := ordinaryPrunedHighMarkIndices N
  have numberPositive : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at lengthPositive)
  have scaleNonneg := (sieveScale_pos numberPositive).le
  have denominatorPositive (q : ℕ) (member : q ∈ marks) :
      0 < ((q : ℝ) - 1) * (level - log (q : ℝ) / length) := by
    have markInfo := (mem_filter.mp (mem_filter.mp member).1).2
    have prime : q.Prime := markInfo.1
    have upper : (q : ℝ) ≤ exp ((65 / 192) * length) := markInfo.2.2
    have one : (1 : ℝ) < q := by exact_mod_cast prime.one_lt
    have logarithm := log_le_log (Nat.cast_pos.mpr prime.pos) upper
    rw [log_exp] at logarithm
    have normalized : log (q : ℝ) / length ≤ 65 / 192 := (div_le_iff₀ lengthPositive).mpr logarithm
    exact mul_pos (sub_pos.mpr one) (by linarith only [normalized, levelLower])
  have kernelNonneg (q : ℕ) (member : q ∈ marks) : 0 ≤ centralHighMarkKernelAt level length q :=
    div_nonneg (sub_nonneg.mpr (revisedUpperLongWeight_le_one length q)) (denominatorPositive q member).le
  have each (q : ℕ) (member : q ∈ marks) :
      (1 - revisedUpperLongWeight length q) * ordinaryPrunedSievedColumn N q bases ≤
        ((2 * 1.78108 * (3 / 32)) * centralHighMarkKernelAt level length q) * sieveScale N := by
    have product := mul_le_mul_of_nonneg_left (selberg q member)
      (sub_nonneg.mpr (revisedUpperLongWeight_le_one length q))
    have weighted := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right EulerGamma.exp_gamma_bounds.2.le
        (show (0 : ℝ) ≤ 2 * (3 / 32) by norm_num)) (kernelNonneg q member)
    calc
      _ ≤ _ := product
      _ = (exp eulerMascheroniConstant * (2 * (3 / 32)) * centralHighMarkKernelAt level length q) * sieveScale N := by
        unfold centralHighMarkKernelAt
        ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right weighted scaleNonneg).trans_eq (by ring)
  unfold ordinaryPrunedHighMarkPayment
  change (∑ q ∈ marks, (1 - revisedUpperLongWeight length q) * ordinaryPrunedSievedColumn N q bases) / 2 ≤ _
  calc
    _ ≤ (∑ q ∈ marks, ((2 * 1.78108 * (3 / 32)) * centralHighMarkKernelAt level length q) * sieveScale N) / 2 :=
      div_le_div_of_nonneg_right (sum_le_sum each) (by norm_num)
    _ = ((1.78108 * (3 / 32)) * (∑ q ∈ marks, centralHighMarkKernelAt level length q)) * sieveScale N := by
      rw [← sum_mul, ← mul_sum]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right weightedReciprocals scaleNonneg

#print axioms centralOrdinaryStrong_marked_restoration
#print axioms centralHighMark_at_level_of_columns

end
end UnifiedSievePilot
