import SprintFinitePaidScoreGap
import SprintSecantWideRow123OrdinaryAssembly
import SprintRow123SwitchedPrincipalPhysical
import SprintSecantWideRow123SpectrumFinal

namespace UnifiedSievePilot

open Real

theorem sprintSecantWideRow123 [ChenSections.GeneralizedRiemannHypothesis] {N : ℕ}
    (even : Even N) (left : ((167 / 2) : ℝ) ≤ log (N : ℝ)) (right : log (N : ℝ) ≤ (84 : ℝ)) :
    (3 / 10000 : ℝ) * sieveScale N < actualOrdinaryScore N - actualSwitchedScore N ∧ HasRepresentation N := by
  have positive : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at left)
  exact sprintFinite_actualGap_of_paidScores (by linarith only [left]) (by linarith only [right])
    (ordinarySecantWideRow123_score_GRH even left right)
    (sprintSecantRow123_diagonal (by norm_num at left ⊢; exact left) (by norm_num at right ⊢; exact right))
    (secantWideRow123Spectrum_row positive (by norm_num at left ⊢; exact left) (by norm_num at right ⊢; exact right))
    (by norm_num [secantWideRow123SpectrumPacked.chargedTicks])
    (by norm_num [secantWideRow123SpectrumPacked.chargedTicks])
    (by norm_num [secantWideRow123SpectrumPacked.chargedTicks])

#print axioms sprintSecantWideRow123

end UnifiedSievePilot
