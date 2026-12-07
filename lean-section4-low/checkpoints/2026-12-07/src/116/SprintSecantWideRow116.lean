import SprintFinitePaidScoreGap
import SprintSecantWideRow116OrdinaryAssembly
import SprintRow116SwitchedPrincipalPhysical
import SprintSecantWideRow116SpectrumFinal

namespace UnifiedSievePilot

open Real

theorem sprintSecantWideRow116 [ChenSections.GeneralizedRiemannHypothesis] {N : ℕ}
    (even : Even N) (left : (80 : ℝ) ≤ log (N : ℝ)) (right : log (N : ℝ) ≤ ((161 / 2) : ℝ)) :
    (3 / 10000 : ℝ) * sieveScale N < actualOrdinaryScore N - actualSwitchedScore N ∧ HasRepresentation N := by
  have positive : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at left)
  exact sprintFinite_actualGap_of_paidScores (by linarith only [left]) (by linarith only [right])
    (ordinarySecantWideRow116_score_GRH even left right)
    (sprintSecantRow116_diagonal (by norm_num at left ⊢; exact left) (by norm_num at right ⊢; exact right))
    (secantWideRow116Spectrum_row positive (by norm_num at left ⊢; exact left) (by norm_num at right ⊢; exact right))
    (by norm_num [secantWideRow116SpectrumPacked.chargedTicks])
    (by norm_num [secantWideRow116SpectrumPacked.chargedTicks])
    (by norm_num [secantWideRow116SpectrumPacked.chargedTicks])

#print axioms sprintSecantWideRow116

end UnifiedSievePilot
