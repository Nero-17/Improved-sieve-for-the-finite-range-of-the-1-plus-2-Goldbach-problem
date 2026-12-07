import SprintFinitePaidScoreGap
import SprintSecantWideRow125OrdinaryAssembly
import SprintRow125SwitchedPrincipalPhysical
import SprintSecantWideRow125SpectrumFinal

namespace UnifiedSievePilot

open Real

theorem sprintSecantWideRow125 [ChenSections.GeneralizedRiemannHypothesis] {N : ℕ}
    (even : Even N) (left : ((169 / 2) : ℝ) ≤ log (N : ℝ)) (right : log (N : ℝ) ≤ (85 : ℝ)) :
    (3 / 10000 : ℝ) * sieveScale N < actualOrdinaryScore N - actualSwitchedScore N ∧ HasRepresentation N := by
  have positive : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at left)
  exact sprintFinite_actualGap_of_paidScores (by linarith only [left]) (by linarith only [right])
    (ordinarySecantWideRow125_score_GRH even left right)
    (sprintSecantRow125_diagonal (by norm_num at left ⊢; exact left) (by norm_num at right ⊢; exact right))
    (secantWideRow125Spectrum_row positive (by norm_num at left ⊢; exact left) (by norm_num at right ⊢; exact right))
    (by norm_num [secantWideRow125SpectrumPacked.chargedTicks])
    (by norm_num [secantWideRow125SpectrumPacked.chargedTicks])
    (by norm_num [secantWideRow125SpectrumPacked.chargedTicks])

#print axioms sprintSecantWideRow125

end UnifiedSievePilot
