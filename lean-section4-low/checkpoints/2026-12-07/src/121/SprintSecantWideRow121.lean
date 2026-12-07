import SprintFinitePaidScoreGap
import SprintSecantWideRow121OrdinaryAssembly
import SprintRow121SwitchedPrincipalPhysical
import SprintSecantWideRow121SpectrumFinal

namespace UnifiedSievePilot

open Real

theorem sprintSecantWideRow121 [ChenSections.GeneralizedRiemannHypothesis] {N : ℕ}
    (even : Even N) (left : ((165 / 2) : ℝ) ≤ log (N : ℝ)) (right : log (N : ℝ) ≤ (83 : ℝ)) :
    (3 / 10000 : ℝ) * sieveScale N < actualOrdinaryScore N - actualSwitchedScore N ∧ HasRepresentation N := by
  have positive : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at left)
  exact sprintFinite_actualGap_of_paidScores (by linarith only [left]) (by linarith only [right])
    (ordinarySecantWideRow121_score_GRH even left right)
    (sprintSecantRow121_diagonal (by norm_num at left ⊢; exact left) (by norm_num at right ⊢; exact right))
    (secantWideRow121Spectrum_row positive (by norm_num at left ⊢; exact left) (by norm_num at right ⊢; exact right))
    (by norm_num [secantWideRow121SpectrumPacked.chargedTicks])
    (by norm_num [secantWideRow121SpectrumPacked.chargedTicks])
    (by norm_num [secantWideRow121SpectrumPacked.chargedTicks])

#print axioms sprintSecantWideRow121

end UnifiedSievePilot
