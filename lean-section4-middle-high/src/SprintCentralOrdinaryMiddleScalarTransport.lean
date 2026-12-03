import SprintCentralOrdinaryMiddleScalarGrid
import SprintCentralOrdinaryUncutBound
import SprintCentralOrdinaryLargeNormalizer
import SprintCentralOrdinarySmallRadius

namespace UnifiedSievePilot

open Real Finset ChenSections

noncomputable section

/-- The minimum mark is the worst case for the retained denominator after
the true cutoff fee. -/
theorem centralOrdinaryMiddle_scalar {length markLog : ℝ}
    (lower : 108 ≤ length) (upper : length ≤ 285) (marked : (21 / 80) * length ≤ markLog) :
    let radiusLog := length / 4 - markLog / 2 + log 1.46 - log length / 2
    (0.48381 * length - markLog) / 7.0129 ≤ 0.2834108 * radiusLog + 0.3664 -
      centralMiddleScalarFee ((3 / 32) * length) (max 0 (radiusLog - (3 / 32) * length)) := by
  intro radiusLog
  let largest := (19 / 160 : ℝ) * length + log 1.46 - log length / 2
  let base := (3 / 32 : ℝ) * length
  have basePositive : 0 < base := by unfold base; linarith only [lower]
  have bounded : radiusLog ≤ largest := by unfold radiusLog largest; linarith only [marked]
  have compared : centralMiddleScalarFee base (max 0 (radiusLog - base)) ≤
      centralMiddleScalarFee base (max 0 (largest - base)) := by
    exact centralMiddleScalarFee_compare basePositive le_rfl (le_max_left _ _)
      (max_le_max le_rfl (sub_le_sub_right bounded base))
  have exactGeometry : largest - radiusLog = (markLog - (21 / 80) * length) / 2 := by
    unfold largest radiusLog
    ring
  have improvement :
      0 ≤ (1 - 7.0129 * 0.2834108 / 2) * (markLog - (21 / 80) * length) :=
    mul_nonneg (by norm_num) (sub_nonneg.mpr marked)
  have worst := centralMiddleScalar_at_lowMark lower upper
  change 0.48381 * length - (21 / 80) * length ≤
    7.0129 * (0.2834108 * largest + 0.3664 - centralMiddleScalarFee base (max 0 (largest - base))) at worst
  change (0.48381 * length - markLog) / 7.0129 ≤
    0.2834108 * radiusLog + 0.3664 - centralMiddleScalarFee base (max 0 (radiusLog - base))
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 7.0129)).mpr
  linarith only [worst, compared, exactGeometry, improvement]

/-- Exact admissible charge for the loss caused by imposing the physical prime cutoff. -/
def CentralOrdinaryMiddleCutoffBound : Prop :=
  ∀ {base radius : ℝ}, (81 / 8 : ℝ) ≤ base → 0 < radius →
    sprintChordSquareNormalizer radius radius - sprintChordSquareNormalizer radius (exp base) ≤
      centralMiddleScalarFee base (max 0 (log radius - base))

private theorem centralOrdinary_middleLargeMarkedNormalizer {N mark : ℕ}
    (cutoffBound : CentralOrdinaryMiddleCutoffBound)
    (lower : 108 ≤ log (N : ℝ)) (upper : log (N : ℝ) ≤ 285)
    (member : mark ∈ ordinaryPrunedHighMarkIndices N)
    (large : 52200 ≤ ordinaryMarkedSquareRadius (log (N : ℝ)) mark) :
    let length := log (N : ℝ)
    (3 / 8 : ℝ) * length * (0.48381 - log (mark : ℝ) / length) /
      (2 * exp eulerMascheroniConstant * 0.73828125) ≤
    sprintChordSquareNormalizer (ordinaryMarkedSquareRadius length mark) (exp ((3 / 32) * length)) := by
  intro length
  let radius := ordinaryMarkedSquareRadius length mark
  let base := (3 / 32 : ℝ) * length
  have positive : 0 < length := by dsimp only [length]; linarith only [lower]
  have atLeast90 : 90 ≤ log (N : ℝ) := by linarith only [lower]
  have geometry := centralOrdinary_largeNormalizerRadius atLeast90 member
  change 0 < radius ∧ CentralLargeNormalizerGeometry radius length ∧
    log radius = length / 4 - log (mark : ℝ) / 2 + log 1.46 - log length / 2 at geometry
  have markInfo := (mem_filter.mp (mem_filter.mp member).1).2
  have primePositive : (0 : ℝ) < mark := Nat.cast_pos.mpr markInfo.1.pos
  have markHigh := (lt_of_not_ge (mem_filter.mp member).2).le
  have markLower := log_le_log (exp_pos _) markHigh
  rw [log_exp] at markLower
  have markUpper := log_le_log primePositive markInfo.2.2
  rw [log_exp] at markUpper
  change (21 / 80) * length ≤ log (mark : ℝ) at markLower
  change log (mark : ℝ) ≤ (65 / 192) * length at markUpper
  have scalar := centralOrdinaryMiddle_scalar lower upper markLower
  dsimp only at scalar
  rw [← geometry.2.2] at scalar
  have cutoff := cutoffBound (base := base)
    (by unfold base; change 81 / 8 ≤ (3 / 32) * log (N : ℝ); linarith only [lower]) geometry.1
  have uncut := centralOrdinary_uncutNormalizer_strong large
  have physical : (0.48381 * length - log (mark : ℝ)) / 7.0129 ≤
      sprintChordSquareNormalizer radius (exp base) := by
    change (0.48381 * length - log (mark : ℝ)) / 7.0129 ≤
      0.2834108 * log radius + 0.3664 - centralMiddleScalarFee base (max 0 (log radius - base)) at scalar
    change 0.2834108 * log radius + 0.3664 ≤ sprintChordSquareNormalizer radius radius at uncut
    linarith only [scalar, cutoff, uncut]
  have coefficient : (7.0129 : ℝ) ≤ (2 * exp eulerMascheroniConstant * 0.73828125) / (3 / 8) := by
    linarith only [EulerGamma.exp_gamma_bounds.1.le]
  calc
    _ = (0.48381 * length - log (mark : ℝ)) / ((2 * exp eulerMascheroniConstant * 0.73828125) / (3 / 8)) := by
      field_simp [positive.ne', (exp_pos eulerMascheroniConstant).ne'] <;> ring
    _ ≤ (0.48381 * length - log (mark : ℝ)) / 7.0129 :=
      div_le_div_of_nonneg_left (by linarith only [positive, markUpper]) (by norm_num) coefficient
    _ ≤ _ := physical

/-- The actual denominator reaches the central level, for every mark and
radius in the middle interval. -/
theorem centralOrdinary_middleMarkedNormalizer_of_cutoff {N mark : ℕ}
    (cutoffBound : CentralOrdinaryMiddleCutoffBound)
    (lower : 108 ≤ log (N : ℝ)) (upper : log (N : ℝ) ≤ 285)
    (member : mark ∈ ordinaryPrunedHighMarkIndices N) :
    let length := log (N : ℝ)
    (3 / 8 : ℝ) * length * (0.48381 - log (mark : ℝ) / length) /
      (2 * exp eulerMascheroniConstant * 0.73828125) ≤
    sprintChordSquareNormalizer (ordinaryMarkedSquareRadius length mark) (exp ((3 / 32) * length)) := by
  intro length
  let radius := ordinaryMarkedSquareRadius length mark
  by_cases large : 52200 ≤ radius
  · exact centralOrdinary_middleLargeMarkedNormalizer cutoffBound lower upper member large
  have atLeast90 : 90 ≤ log (N : ℝ) := by linarith only [lower]
  have cutoff : 0 < length := by dsimp only [length]; linarith only [lower]
  have asBefore :
      (3 / 8 : ℝ) * length * (0.485655 - log (mark : ℝ) / length) /
        (2 * exp eulerMascheroniConstant * 0.73828125) ≤
      sprintChordSquareNormalizer radius (exp ((3 / 32) * length)) := by
    by_cases small : radius < 835
    · exact centralOrdinary_smallMarkedNormalizer atLeast90 member small
    · exact centralOrdinary_largeMarkedNormalizer_of_radius atLeast90 member
        (le_of_not_gt small) (lt_of_not_ge large)
  refine le_trans ?_ asBefore
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith

#print axioms centralOrdinaryMiddle_scalar
#print axioms centralOrdinary_middleMarkedNormalizer_of_cutoff

end

end UnifiedSievePilot
