import SprintCentralOrdinaryLargeNormalizer
import SprintCentralOrdinarySmallRadius

namespace UnifiedSievePilot

open Real Finset ChenSections

/-- The actual high-mark Selberg denominator reaches effective level 0.485655
throughout the initial central height interval. -/
theorem centralOrdinary_initialMarkedNormalizer {N mark : ℕ}
    (lower : 90 ≤ log (N : ℝ)) (upper : log (N : ℝ) ≤ 108)
    (member : mark ∈ ordinaryPrunedHighMarkIndices N) :
    let length := log (N : ℝ)
    (3 / 8 : ℝ) * length * (0.485655 - log (mark : ℝ) / length) /
      (2 * exp eulerMascheroniConstant * 0.73828125) ≤
    sprintChordSquareNormalizer (ordinaryMarkedSquareRadius length mark)
      (exp ((3 / 32) * length)) := by
  by_cases small : ordinaryMarkedSquareRadius (log (N : ℝ)) mark < 835
  · exact centralOrdinary_smallMarkedNormalizer lower member small
  · exact centralOrdinary_largeMarkedNormalizer lower upper member (le_of_not_gt small)

#print axioms centralOrdinary_initialMarkedNormalizer

end UnifiedSievePilot
