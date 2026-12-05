import SprintFinitePaidScoreGap
import SprintSecantWideRow096OrdinaryAssembly
import SprintRow096SwitchedPrincipalPhysical
import SprintSecantWideRow096SpectrumFinal

namespace UnifiedSievePilot

open Real

theorem sprintSecantWideRow096 [ChenSections.GeneralizedRiemannHypothesis] {N : ℕ}
    (even : Even N) (left : (70 : ℝ) ≤ log (N : ℝ)) (right : log (N : ℝ) ≤ ((141 / 2) : ℝ)) :
    (3 / 10000 : ℝ) * sieveScale N < actualOrdinaryScore N - actualSwitchedScore N ∧ HasRepresentation N := by
  have positive : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at left)
  exact sprintFinite_actualGap_of_paidScores (by linarith only [left]) (by linarith only [right])
    (ordinarySecantWideRow096_score_GRH even left right)
    (sprintSecantRow096_diagonal (by norm_num at left ⊢; exact left) (by norm_num at right ⊢; exact right))
    (secantWideRow096Spectrum_row positive (by norm_num at left ⊢; exact left) (by norm_num at right ⊢; exact right))
    (by norm_num [secantWideRow096SpectrumPacked.chargedTicks])
    (by norm_num [secantWideRow096SpectrumPacked.chargedTicks])
    (by norm_num [secantWideRow096SpectrumPacked.chargedTicks])

#print axioms sprintSecantWideRow096

end UnifiedSievePilot
