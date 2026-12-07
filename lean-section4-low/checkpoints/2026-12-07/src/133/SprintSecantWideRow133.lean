import SprintFinitePaidScoreGap
import SprintSecantWideRow133OrdinaryAssembly
import SprintRow133SwitchedPrincipalPhysical
import SprintSecantWideRow133SpectrumFinal

namespace UnifiedSievePilot

open Real

theorem sprintSecantWideRow133 [ChenSections.GeneralizedRiemannHypothesis] {N : ℕ}
    (even : Even N) (left : ((177 / 2) : ℝ) ≤ log (N : ℝ)) (right : log (N : ℝ) ≤ (89 : ℝ)) :
    (3 / 10000 : ℝ) * sieveScale N < actualOrdinaryScore N - actualSwitchedScore N ∧ HasRepresentation N := by
  have positive : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at left)
  exact sprintFinite_actualGap_of_paidScores (by linarith only [left]) (by linarith only [right])
    (ordinarySecantWideRow133_score_GRH even left right)
    (sprintSecantRow133_diagonal (by norm_num at left ⊢; exact left) (by norm_num at right ⊢; exact right))
    (secantWideRow133Spectrum_row positive (by norm_num at left ⊢; exact left) (by norm_num at right ⊢; exact right))
    (by norm_num [secantWideRow133SpectrumPacked.chargedTicks])
    (by norm_num [secantWideRow133SpectrumPacked.chargedTicks])
    (by norm_num [secantWideRow133SpectrumPacked.chargedTicks])

#print axioms sprintSecantWideRow133

end UnifiedSievePilot
