import SprintCentralOrdinaryMiddleScalarTransport
import SprintCentralOrdinaryCutoffLatePrice

namespace UnifiedSievePilot

open Real Finset ChenSections

/-- The actual denominator reaches the central level for every mark and
radius for all heights from 108 through 285. -/
theorem centralOrdinary_middleMarkedNormalizer [GeneralizedRiemannHypothesis] {N mark : ℕ}
    (lower : 108 ≤ log (N : ℝ)) (upper : log (N : ℝ) ≤ 285)
    (member : mark ∈ ordinaryPrunedHighMarkIndices N) :
    let length := log (N : ℝ)
    (3 / 8 : ℝ) * length * (0.48381 - log (mark : ℝ) / length) /
      (2 * exp eulerMascheroniConstant * 0.73828125) ≤
    sprintChordSquareNormalizer (ordinaryMarkedSquareRadius length mark) (exp ((3 / 32) * length)) :=
  centralOrdinary_middleMarkedNormalizer_of_cutoff
    (fun baseLower radiusPositive => centralOrdinary_cutoffLate_price baseLower radiusPositive)
    lower upper member

#print axioms centralOrdinary_middleMarkedNormalizer

end UnifiedSievePilot
