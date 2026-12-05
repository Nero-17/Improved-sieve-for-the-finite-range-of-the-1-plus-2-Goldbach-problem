import SprintLowAcceptedPrefix054
import SprintBatchRow055
import SprintBatchRow056
import SprintBatchRow057
import SprintBatchRow058

namespace UnifiedSievePilot

open Real ChenSections

theorem sprintBatchLowRangeThrough058 [GeneralizedRiemannHypothesis] {N : ℕ}
    (even : Even N) (left : (4283 / 100 : ℝ) ≤ log (N : ℝ))
    (right : log (N : ℝ) ≤ (443/8 : ℝ)) :
    (3 / 10000 : ℝ) * sieveScale N < actualOrdinaryScore N - actualSwitchedScore N ∧ HasRepresentation N := by
  by_cases earlier : log (N : ℝ) ≤ (54 : ℝ)
  · exact sprintBatchLowRangeThrough054 even left (by norm_num only [div_one] at earlier ⊢; exact earlier)
  by_cases through055 : log (N : ℝ) ≤ (163/3 : ℝ)
  · exact sprintBatchRow055 even (by have h := le_of_not_ge earlier; linarith only [h]) (by norm_num only [div_one] at through055 ⊢; exact through055)
  by_cases through056 : log (N : ℝ) ≤ (164/3 : ℝ)
  · exact sprintBatchRow056 even (by have h := le_of_not_ge through055; linarith only [h]) (by norm_num only [div_one] at through056 ⊢; exact through056)
  by_cases through057 : log (N : ℝ) ≤ (55 : ℝ)
  · exact sprintBatchRow057 even (by have h := le_of_not_ge through056; linarith only [h]) (by norm_num only [div_one] at through057 ⊢; exact through057)
  exact sprintBatchRow058 even (by have h := le_of_not_ge through057; linarith only [h]) (by norm_num only [div_one] at right ⊢; exact right)

#print axioms sprintBatchLowRangeThrough058

end UnifiedSievePilot
