import SprintFinitePaidScoreGap
import SprintSecantWideRow131OrdinaryAssembly
import SprintRow131SwitchedPrincipalPhysical
import SprintSecantWideRow131SpectrumFinal

namespace UnifiedSievePilot

open Real

theorem sprintSecantWideRow131 [ChenSections.GeneralizedRiemannHypothesis] {N : ℕ}
    (even : Even N) (left : ((175 / 2) : ℝ) ≤ log (N : ℝ)) (right : log (N : ℝ) ≤ (88 : ℝ)) :
    (3 / 10000 : ℝ) * sieveScale N < actualOrdinaryScore N - actualSwitchedScore N ∧ HasRepresentation N := by
  have positive : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at left)
  exact sprintFinite_actualGap_of_paidScores (by linarith only [left]) (by linarith only [right])
    (ordinarySecantWideRow131_score_GRH even left right)
    (sprintSecantRow131_diagonal (by norm_num at left ⊢; exact left) (by norm_num at right ⊢; exact right))
    (secantWideRow131Spectrum_row positive (by norm_num at left ⊢; exact left) (by norm_num at right ⊢; exact right))
    (by norm_num [secantWideRow131SpectrumPacked.chargedTicks])
    (by norm_num [secantWideRow131SpectrumPacked.chargedTicks])
    (by norm_num [secantWideRow131SpectrumPacked.chargedTicks])

#print axioms sprintSecantWideRow131

end UnifiedSievePilot
