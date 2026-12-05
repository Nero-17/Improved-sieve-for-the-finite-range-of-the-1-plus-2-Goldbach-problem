import SprintFinitePaidScoreGap
import SprintSecantWideRow105OrdinaryAssembly
import SprintRow105SwitchedPrincipalPhysical
import SprintSecantWideRow105SpectrumFinal

namespace UnifiedSievePilot

open Real

theorem sprintSecantWideRow105 [ChenSections.GeneralizedRiemannHypothesis] {N : ℕ}
    (even : Even N) (left : ((149 / 2) : ℝ) ≤ log (N : ℝ)) (right : log (N : ℝ) ≤ (75 : ℝ)) :
    (3 / 10000 : ℝ) * sieveScale N < actualOrdinaryScore N - actualSwitchedScore N ∧ HasRepresentation N := by
  have positive : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at left)
  exact sprintFinite_actualGap_of_paidScores (by linarith only [left]) (by linarith only [right])
    (ordinarySecantWideRow105_score_GRH even left right)
    (sprintSecantRow105_diagonal (by norm_num at left ⊢; exact left) (by norm_num at right ⊢; exact right))
    (secantWideRow105Spectrum_row positive (by norm_num at left ⊢; exact left) (by norm_num at right ⊢; exact right))
    (by norm_num [secantWideRow105SpectrumPacked.chargedTicks])
    (by norm_num [secantWideRow105SpectrumPacked.chargedTicks])
    (by norm_num [secantWideRow105SpectrumPacked.chargedTicks])

#print axioms sprintSecantWideRow105

end UnifiedSievePilot
