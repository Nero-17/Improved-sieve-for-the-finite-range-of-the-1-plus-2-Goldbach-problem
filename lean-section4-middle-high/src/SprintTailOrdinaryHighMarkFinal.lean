import SprintTailOrdinaryHighMarkComplete
import SprintTailOrdinaryCutoffPrice

namespace UnifiedSievePilot

open Real Finset ChenSections

/-- The actual high marked column at the paper's ordinary effective level. -/
theorem sprintTailOrdinaryHighMark_GRH [GeneralizedRiemannHypothesis] {N mark : ℕ}
    (tail : 280 ≤ log (N : ℝ)) (member : mark ∈ ordinaryPrunedHighMarkIndices N)
    (bases : Finset ℕ) (primeBases : ∀ p ∈ bases, p.Prime) (basesBound : bases.card ≤ 512) :
    ordinaryPrunedSievedColumn N mark bases ≤
      (2 * exp eulerMascheroniConstant * (3 / 32) /
        (((mark : ℝ) - 1) * (0.4838 - log (mark : ℝ) / log (N : ℝ)))) * sieveScale N := by
  have lengthPositive : 0 < log (N : ℝ) := by linarith only [tail]
  have markPrime := (mem_filter.mp (mem_filter.mp member).1).2.1
  have radiusPositive : 0 < ordinaryMarkedSquareRadius (log (N : ℝ)) mark := by
    unfold ordinaryMarkedSquareRadius
    have markPositive : 0 < (mark : ℝ) := Nat.cast_pos.mpr markPrime.pos
    positivity
  exact sprintTailOrdinaryHighMark_of_cutoffPrice tail member bases primeBases basesBound
    (sprintTailOrdinaryOmittedSquareMass_price tail radiusPositive)

#print axioms sprintTailOrdinaryHighMark_GRH

end UnifiedSievePilot
