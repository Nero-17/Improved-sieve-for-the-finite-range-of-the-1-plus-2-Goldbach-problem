import SprintRow007PrincipalBudget
import SprintRow007PrincipalFinal
import SprintRow007SignedFinal
import SprintLowOrdinaryRow007Actual

namespace UnifiedSievePilot

open Real ChenSections

/-- The actual strict sieve gap and representation on the seventh low row. -/
theorem sprintFiniteRow007 [GeneralizedRiemannHypothesis] {N : ℕ}
    (even : Even N) (left : (4355 / 100 : ℝ) ≤ log (N : ℝ)) (right : log (N : ℝ) ≤ 4379 / 100) :
    (3 / 10000 : ℝ) * sieveScale N < actualOrdinaryScore N - actualSwitchedScore N ∧
      HasRepresentation N := by
  have positive : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at left)
  have leftDecimal : (43.55 : ℝ) ≤ log (N : ℝ) := by convert left using 1 <;> norm_num
  have rightDecimal : log (N : ℝ) ≤ 43.79 := by convert right using 1 <;> norm_num
  exact sprintRow007_actualGap_of_prices leftDecimal rightDecimal
    (ordinaryLow007_actualScore_GRH even left right)
    (sprintRow007Principal_diagonal leftDecimal rightDecimal)
    (sprintRow007Signed_spectrum positive leftDecimal rightDecimal)

#print axioms sprintFiniteRow007

end UnifiedSievePilot
