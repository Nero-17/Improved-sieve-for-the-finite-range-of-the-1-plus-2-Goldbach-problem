import SprintFinitePaidScoreGap
import SprintSecantWideRow101OrdinaryAssembly
import SprintRow101SwitchedPrincipalPhysical
import SprintSecantWideRow101SpectrumFinal

namespace UnifiedSievePilot

open Real

theorem sprintSecantWideRow101 [ChenSections.GeneralizedRiemannHypothesis] {N : ℕ}
    (even : Even N) (left : ((145 / 2) : ℝ) ≤ log (N : ℝ)) (right : log (N : ℝ) ≤ (73 : ℝ)) :
    (3 / 10000 : ℝ) * sieveScale N < actualOrdinaryScore N - actualSwitchedScore N ∧ HasRepresentation N := by
  have positive : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at left)
  exact sprintFinite_actualGap_of_paidScores (by linarith only [left]) (by linarith only [right])
    (ordinarySecantWideRow101_score_GRH even left right)
    (sprintSecantRow101_diagonal (by norm_num at left ⊢; exact left) (by norm_num at right ⊢; exact right))
    (secantWideRow101Spectrum_row positive (by norm_num at left ⊢; exact left) (by norm_num at right ⊢; exact right))
    (by norm_num [secantWideRow101SpectrumPacked.chargedTicks])
    (by norm_num [secantWideRow101SpectrumPacked.chargedTicks])
    (by norm_num [secantWideRow101SpectrumPacked.chargedTicks])

#print axioms sprintSecantWideRow101

end UnifiedSievePilot
