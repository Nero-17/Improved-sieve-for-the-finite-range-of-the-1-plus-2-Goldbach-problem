import SprintFinitePaidScoreGap
import SprintSecantWideRow104OrdinaryAssembly
import SprintRow104SwitchedPrincipalPhysical
import SprintSecantWideRow104SpectrumFinal

namespace UnifiedSievePilot

open Real

theorem sprintSecantWideRow104 [ChenSections.GeneralizedRiemannHypothesis] {N : ℕ}
    (even : Even N) (left : (74 : ℝ) ≤ log (N : ℝ)) (right : log (N : ℝ) ≤ ((149 / 2) : ℝ)) :
    (3 / 10000 : ℝ) * sieveScale N < actualOrdinaryScore N - actualSwitchedScore N ∧ HasRepresentation N := by
  have positive : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at left)
  exact sprintFinite_actualGap_of_paidScores (by linarith only [left]) (by linarith only [right])
    (ordinarySecantWideRow104_score_GRH even left right)
    (sprintSecantRow104_diagonal (by norm_num at left ⊢; exact left) (by norm_num at right ⊢; exact right))
    (secantWideRow104Spectrum_row positive (by norm_num at left ⊢; exact left) (by norm_num at right ⊢; exact right))
    (by norm_num [secantWideRow104SpectrumPacked.chargedTicks])
    (by norm_num [secantWideRow104SpectrumPacked.chargedTicks])
    (by norm_num [secantWideRow104SpectrumPacked.chargedTicks])

#print axioms sprintSecantWideRow104

end UnifiedSievePilot
