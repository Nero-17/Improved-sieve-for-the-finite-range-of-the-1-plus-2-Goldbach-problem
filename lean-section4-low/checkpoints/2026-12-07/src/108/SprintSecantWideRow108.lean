import SprintFinitePaidScoreGap
import SprintSecantWideRow108OrdinaryAssembly
import SprintRow108SwitchedPrincipalPhysical
import SprintSecantWideRow108SpectrumFinal

namespace UnifiedSievePilot

open Real

theorem sprintSecantWideRow108 [ChenSections.GeneralizedRiemannHypothesis] {N : ℕ}
    (even : Even N) (left : (76 : ℝ) ≤ log (N : ℝ)) (right : log (N : ℝ) ≤ ((153 / 2) : ℝ)) :
    (3 / 10000 : ℝ) * sieveScale N < actualOrdinaryScore N - actualSwitchedScore N ∧ HasRepresentation N := by
  have positive : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at left)
  exact sprintFinite_actualGap_of_paidScores (by linarith only [left]) (by linarith only [right])
    (ordinarySecantWideRow108_score_GRH even left right)
    (sprintSecantRow108_diagonal (by norm_num at left ⊢; exact left) (by norm_num at right ⊢; exact right))
    (secantWideRow108Spectrum_row positive (by norm_num at left ⊢; exact left) (by norm_num at right ⊢; exact right))
    (by norm_num [secantWideRow108SpectrumPacked.chargedTicks])
    (by norm_num [secantWideRow108SpectrumPacked.chargedTicks])
    (by norm_num [secantWideRow108SpectrumPacked.chargedTicks])

#print axioms sprintSecantWideRow108

end UnifiedSievePilot
