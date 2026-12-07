import SprintFinitePaidScoreGap
import SprintSecantWideRow113OrdinaryAssembly
import SprintRow113SwitchedPrincipalPhysical
import SprintSecantWideRow113SpectrumFinal

namespace UnifiedSievePilot

open Real

theorem sprintSecantWideRow113 [ChenSections.GeneralizedRiemannHypothesis] {N : ℕ}
    (even : Even N) (left : ((157 / 2) : ℝ) ≤ log (N : ℝ)) (right : log (N : ℝ) ≤ (79 : ℝ)) :
    (3 / 10000 : ℝ) * sieveScale N < actualOrdinaryScore N - actualSwitchedScore N ∧ HasRepresentation N := by
  have positive : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at left)
  exact sprintFinite_actualGap_of_paidScores (by linarith only [left]) (by linarith only [right])
    (ordinarySecantWideRow113_score_GRH even left right)
    (sprintSecantRow113_diagonal (by norm_num at left ⊢; exact left) (by norm_num at right ⊢; exact right))
    (secantWideRow113Spectrum_row positive (by norm_num at left ⊢; exact left) (by norm_num at right ⊢; exact right))
    (by norm_num [secantWideRow113SpectrumPacked.chargedTicks])
    (by norm_num [secantWideRow113SpectrumPacked.chargedTicks])
    (by norm_num [secantWideRow113SpectrumPacked.chargedTicks])

#print axioms sprintSecantWideRow113

end UnifiedSievePilot
