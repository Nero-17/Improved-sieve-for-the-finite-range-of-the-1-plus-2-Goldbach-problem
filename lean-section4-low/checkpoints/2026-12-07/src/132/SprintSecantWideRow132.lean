import SprintFinitePaidScoreGap
import SprintSecantWideRow132OrdinaryAssembly
import SprintRow132SwitchedPrincipalPhysical
import SprintSecantWideRow132SpectrumFinal

namespace UnifiedSievePilot

open Real

theorem sprintSecantWideRow132 [ChenSections.GeneralizedRiemannHypothesis] {N : ℕ}
    (even : Even N) (left : (88 : ℝ) ≤ log (N : ℝ)) (right : log (N : ℝ) ≤ ((177 / 2) : ℝ)) :
    (3 / 10000 : ℝ) * sieveScale N < actualOrdinaryScore N - actualSwitchedScore N ∧ HasRepresentation N := by
  have positive : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at left)
  exact sprintFinite_actualGap_of_paidScores (by linarith only [left]) (by linarith only [right])
    (ordinarySecantWideRow132_score_GRH even left right)
    (sprintSecantRow132_diagonal (by norm_num at left ⊢; exact left) (by norm_num at right ⊢; exact right))
    (secantWideRow132Spectrum_row positive (by norm_num at left ⊢; exact left) (by norm_num at right ⊢; exact right))
    (by norm_num [secantWideRow132SpectrumPacked.chargedTicks])
    (by norm_num [secantWideRow132SpectrumPacked.chargedTicks])
    (by norm_num [secantWideRow132SpectrumPacked.chargedTicks])

#print axioms sprintSecantWideRow132

end UnifiedSievePilot
