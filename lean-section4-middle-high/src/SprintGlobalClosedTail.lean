import SprintGlobalHandoff
import SprintTailDistributionClosed

namespace UnifiedSievePilot

open Real

/-- The verified finite upper theorem and companion half-line theorem share
the cutoff 4600 and together cover all logarithms at least 280. -/
theorem sprintRepresentation_of_log_ge_280
    (grh : ChenSections.GeneralizedRiemannHypothesis) {N : ℕ}
    (even : Even N) (lower : 280 ≤ log (N : ℝ)) : PrimeOrDistinctSemiprime N := by
  letI := grh
  by_cases belowHandoff : log (N : ℝ) ≤ 4600
  · have lengthPositive : 0 < log (N : ℝ) := by linarith only [lower]
    have positive : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at lengthPositive)
    have margin := sprintTail_range_margin_closed N even lower belowHandoff
    have positiveMargin : 0 < (3 / 10000 : ℝ) * sieveScale N :=
      mul_pos (by norm_num) (sieveScale_pos positive)
    exact (representation_of_actual_scores lengthPositive (sub_pos.mp (positiveMargin.trans margin))).prime_or_distinct_product
  · exact representation_of_log_ge_4600 grh N even (le_of_not_ge belowHandoff)

/-- The global handoff now supplies the upper range internally. -/
theorem sprintGlobalTheorem_of_binary_and_lower_ranges
    (grh : ChenSections.GeneralizedRiemannHypothesis)
    (binary : BinaryGoldbachUpTo binaryGoldbachLimit)
    (low : SprintRangeMargin 42.83 90)
    (middle : SprintRangeMargin 90 285)
    {N : ℕ} (atLeastFour : 4 ≤ N) (even : Even N) : PrimeOrDistinctSemiprime N := by
  letI := grh
  exact sprintGlobalTheorem_of_binary_and_range grh binary low middle sprintTail_range_margin_closed atLeastFour even

#print axioms sprintRepresentation_of_log_ge_280
#print axioms sprintGlobalTheorem_of_binary_and_lower_ranges

end UnifiedSievePilot
