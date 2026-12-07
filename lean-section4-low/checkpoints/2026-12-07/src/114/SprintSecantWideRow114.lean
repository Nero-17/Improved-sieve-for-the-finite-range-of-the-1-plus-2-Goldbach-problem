import SprintFinitePaidScoreGap
import SprintSecantWideRow114OrdinaryAssembly
import SprintRow114SwitchedPrincipalPhysical
import SprintSecantWideRow114SpectrumFinal

namespace UnifiedSievePilot

open Real

theorem sprintSecantWideRow114 [ChenSections.GeneralizedRiemannHypothesis] {N : ℕ}
    (even : Even N) (left : (79 : ℝ) ≤ log (N : ℝ)) (right : log (N : ℝ) ≤ ((159 / 2) : ℝ)) :
    (3 / 10000 : ℝ) * sieveScale N < actualOrdinaryScore N - actualSwitchedScore N ∧ HasRepresentation N := by
  have positive : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at left)
  exact sprintFinite_actualGap_of_paidScores (by linarith only [left]) (by linarith only [right])
    (ordinarySecantWideRow114_score_GRH even left right)
    (sprintSecantRow114_diagonal (by norm_num at left ⊢; exact left) (by norm_num at right ⊢; exact right))
    (secantWideRow114Spectrum_row positive (by norm_num at left ⊢; exact left) (by norm_num at right ⊢; exact right))
    (by norm_num [secantWideRow114SpectrumPacked.chargedTicks])
    (by norm_num [secantWideRow114SpectrumPacked.chargedTicks])
    (by norm_num [secantWideRow114SpectrumPacked.chargedTicks])

#print axioms sprintSecantWideRow114

end UnifiedSievePilot
