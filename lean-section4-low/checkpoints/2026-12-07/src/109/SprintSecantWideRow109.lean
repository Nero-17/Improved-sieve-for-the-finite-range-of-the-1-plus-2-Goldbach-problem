import SprintFinitePaidScoreGap
import SprintSecantWideRow109OrdinaryAssembly
import SprintRow109SwitchedPrincipalPhysical
import SprintSecantWideRow109SpectrumFinal

namespace UnifiedSievePilot

open Real

theorem sprintSecantWideRow109 [ChenSections.GeneralizedRiemannHypothesis] {N : ℕ}
    (even : Even N) (left : ((153 / 2) : ℝ) ≤ log (N : ℝ)) (right : log (N : ℝ) ≤ (77 : ℝ)) :
    (3 / 10000 : ℝ) * sieveScale N < actualOrdinaryScore N - actualSwitchedScore N ∧ HasRepresentation N := by
  have positive : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at left)
  exact sprintFinite_actualGap_of_paidScores (by linarith only [left]) (by linarith only [right])
    (ordinarySecantWideRow109_score_GRH even left right)
    (sprintSecantRow109_diagonal (by norm_num at left ⊢; exact left) (by norm_num at right ⊢; exact right))
    (secantWideRow109Spectrum_row positive (by norm_num at left ⊢; exact left) (by norm_num at right ⊢; exact right))
    (by norm_num [secantWideRow109SpectrumPacked.chargedTicks])
    (by norm_num [secantWideRow109SpectrumPacked.chargedTicks])
    (by norm_num [secantWideRow109SpectrumPacked.chargedTicks])

#print axioms sprintSecantWideRow109

end UnifiedSievePilot
