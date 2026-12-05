import SprintFinitePaidScoreGap
import SprintSecantWideRow106OrdinaryAssembly
import SprintRow106SwitchedPrincipalPhysical
import SprintSecantWideRow106SpectrumFinal

namespace UnifiedSievePilot

open Real

theorem sprintSecantWideRow106 [ChenSections.GeneralizedRiemannHypothesis] {N : ℕ}
    (even : Even N) (left : (75 : ℝ) ≤ log (N : ℝ)) (right : log (N : ℝ) ≤ ((151 / 2) : ℝ)) :
    (3 / 10000 : ℝ) * sieveScale N < actualOrdinaryScore N - actualSwitchedScore N ∧ HasRepresentation N := by
  have positive : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at left)
  exact sprintFinite_actualGap_of_paidScores (by linarith only [left]) (by linarith only [right])
    (ordinarySecantWideRow106_score_GRH even left right)
    (sprintSecantRow106_diagonal (by norm_num at left ⊢; exact left) (by norm_num at right ⊢; exact right))
    (secantWideRow106Spectrum_row positive (by norm_num at left ⊢; exact left) (by norm_num at right ⊢; exact right))
    (by norm_num [secantWideRow106SpectrumPacked.chargedTicks])
    (by norm_num [secantWideRow106SpectrumPacked.chargedTicks])
    (by norm_num [secantWideRow106SpectrumPacked.chargedTicks])

#print axioms sprintSecantWideRow106

end UnifiedSievePilot
