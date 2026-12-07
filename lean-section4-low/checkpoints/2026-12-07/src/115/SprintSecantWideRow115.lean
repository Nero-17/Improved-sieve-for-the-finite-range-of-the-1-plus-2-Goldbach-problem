import SprintFinitePaidScoreGap
import SprintSecantWideRow115OrdinaryAssembly
import SprintRow115SwitchedPrincipalPhysical
import SprintSecantWideRow115SpectrumFinal

namespace UnifiedSievePilot

open Real

theorem sprintSecantWideRow115 [ChenSections.GeneralizedRiemannHypothesis] {N : ℕ}
    (even : Even N) (left : ((159 / 2) : ℝ) ≤ log (N : ℝ)) (right : log (N : ℝ) ≤ (80 : ℝ)) :
    (3 / 10000 : ℝ) * sieveScale N < actualOrdinaryScore N - actualSwitchedScore N ∧ HasRepresentation N := by
  have positive : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at left)
  exact sprintFinite_actualGap_of_paidScores (by linarith only [left]) (by linarith only [right])
    (ordinarySecantWideRow115_score_GRH even left right)
    (sprintSecantRow115_diagonal (by norm_num at left ⊢; exact left) (by norm_num at right ⊢; exact right))
    (secantWideRow115Spectrum_row positive (by norm_num at left ⊢; exact left) (by norm_num at right ⊢; exact right))
    (by norm_num [secantWideRow115SpectrumPacked.chargedTicks])
    (by norm_num [secantWideRow115SpectrumPacked.chargedTicks])
    (by norm_num [secantWideRow115SpectrumPacked.chargedTicks])

#print axioms sprintSecantWideRow115

end UnifiedSievePilot
