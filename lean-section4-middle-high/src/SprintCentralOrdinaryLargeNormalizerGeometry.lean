import SprintCentralOrdinaryLargeNormalizerGrid
import SprintTailOrdinarySquareGeometry

namespace UnifiedSievePilot

open Real Finset

theorem centralOrdinary_largeNormalizerRadius {N mark : ℕ}
    (lengthLower : 90 ≤ log (N : ℝ)) (member : mark ∈ ordinaryPrunedHighMarkIndices N) :
    let length := log (N : ℝ)
    let radius := ordinaryMarkedSquareRadius length mark
    0 < radius ∧ CentralLargeNormalizerGeometry radius length ∧
      log radius = length / 4 - log (mark : ℝ) / 2 + log 1.46 - log length / 2 := by
  intro length radius
  have lengthPositive : 0 < length := by dsimp [length]; linarith only [lengthLower]
  have prime := (mem_filter.mp (mem_filter.mp member).1).2.1
  have markPositive : (0 : ℝ) < mark := Nat.cast_pos.mpr prime.pos
  have markHigh := (lt_of_not_ge (mem_filter.mp member).2).le
  have markLower := log_le_log (exp_pos _) markHigh
  rw [log_exp] at markLower
  change (21 / 80) * length ≤ log (mark : ℝ) at markLower
  have radiusEq := sprintTailOrdinarySquareRadius_eq lengthPositive prime.pos
  have exactRadius : log radius = length / 4 - log (mark : ℝ) / 2 + log 1.46 - log length / 2 := by
    unfold radius
    rw [radiusEq]
    unfold sprintTailOrdinarySquareRadius
    rw [log_div (by positivity) (sqrt_pos.mpr lengthPositive).ne',
      log_mul (by norm_num) (exp_pos _).ne', log_exp, log_sqrt lengthPositive.le]
    ring
  refine ⟨?_, ?_, exactRadius⟩
  · unfold radius
    rw [radiusEq]
    unfold sprintTailOrdinarySquareRadius
    positivity
  · unfold CentralLargeNormalizerGeometry
    rw [exactRadius]
    linarith only [markLower]

theorem centralOrdinary_largeNormalizerRadius_lt {radius length : ℝ}
    (positive : 0 < radius) (lower : 90 ≤ length) (upper : length ≤ 108)
    (geometry : CentralLargeNormalizerGeometry radius length) : radius < 52200 := by
  have endpointChecked :
      (19 / 160 : ℚ) * 108 + (ordinaryRationalLogStep 146 100 9).2 -
        (ordinaryRationalLog 108 6 9).1 / 2 < (ordinaryRationalLog 52200 15 9).1 := by
    decide +kernel
  have signed := (Rat.cast_lt (K := ℝ)).mpr endpointChecked
  push_cast at signed
  norm_num at signed
  have boundFactor := (ordinaryRationalLogStep_sound (numerator := 146) (denominator := 100)
    (by decide) (by decide) 9).2
  norm_num at boundFactor
  have logHeight := (ordinaryRationalLog_sound (input := 108) (scale := 6) (by decide) 9).1
  norm_num at logHeight
  have logCeiling := (ordinaryRationalLog_sound (input := 52200) (scale := 15) (by decide) 9).1
  norm_num at logCeiling
  have endpoint : (19 / 160 : ℝ) * 108 + log 1.46 - log 108 / 2 < log 52200 := by
    linarith only [signed, boundFactor, logHeight, logCeiling]
  have slope := centralLargeNormalizer_logIncrease lower upper
  have physical : log radius ≤ (19 / 160 : ℝ) * 108 + log 1.46 - log 108 / 2 := by
    unfold CentralLargeNormalizerGeometry at geometry
    linarith only [geometry, slope, upper]
  exact (log_lt_log_iff positive (by norm_num)).mp (physical.trans_lt endpoint)

#print axioms centralOrdinary_largeNormalizerRadius
#print axioms centralOrdinary_largeNormalizerRadius_lt

end UnifiedSievePilot
