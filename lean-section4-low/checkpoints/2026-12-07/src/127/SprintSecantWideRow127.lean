import SprintFinitePaidScoreGap
import SprintSecantWideRow127OrdinaryAssembly
import SprintRow127SwitchedPrincipalPhysical
import SprintSecantWideRow127SpectrumFinal

namespace UnifiedSievePilot

open Real

theorem sprintSecantWideRow127 [ChenSections.GeneralizedRiemannHypothesis] {N : ℕ}
    (even : Even N) (left : ((171 / 2) : ℝ) ≤ log (N : ℝ)) (right : log (N : ℝ) ≤ (86 : ℝ)) :
    (3 / 10000 : ℝ) * sieveScale N < actualOrdinaryScore N - actualSwitchedScore N ∧ HasRepresentation N := by
  have positive : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at left)
  exact sprintFinite_actualGap_of_paidScores (by linarith only [left]) (by linarith only [right])
    (ordinarySecantWideRow127_score_GRH even left right)
    (sprintSecantRow127_diagonal (by norm_num at left ⊢; exact left) (by norm_num at right ⊢; exact right))
    (secantWideRow127Spectrum_row positive (by norm_num at left ⊢; exact left) (by norm_num at right ⊢; exact right))
    (by norm_num [secantWideRow127SpectrumPacked.chargedTicks])
    (by norm_num [secantWideRow127SpectrumPacked.chargedTicks])
    (by norm_num [secantWideRow127SpectrumPacked.chargedTicks])

#print axioms sprintSecantWideRow127

end UnifiedSievePilot
