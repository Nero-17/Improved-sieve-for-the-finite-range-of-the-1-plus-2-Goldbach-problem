import SprintFinitePaidScoreGap
import SprintSecantWideRow111OrdinaryAssembly
import SprintRow111SwitchedPrincipalPhysical
import SprintSecantWideRow111SpectrumFinal

namespace UnifiedSievePilot

open Real

theorem sprintSecantWideRow111 [ChenSections.GeneralizedRiemannHypothesis] {N : ℕ}
    (even : Even N) (left : ((155 / 2) : ℝ) ≤ log (N : ℝ)) (right : log (N : ℝ) ≤ (78 : ℝ)) :
    (3 / 10000 : ℝ) * sieveScale N < actualOrdinaryScore N - actualSwitchedScore N ∧ HasRepresentation N := by
  have positive : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at left)
  exact sprintFinite_actualGap_of_paidScores (by linarith only [left]) (by linarith only [right])
    (ordinarySecantWideRow111_score_GRH even left right)
    (sprintSecantRow111_diagonal (by norm_num at left ⊢; exact left) (by norm_num at right ⊢; exact right))
    (secantWideRow111Spectrum_row positive (by norm_num at left ⊢; exact left) (by norm_num at right ⊢; exact right))
    (by norm_num [secantWideRow111SpectrumPacked.chargedTicks])
    (by norm_num [secantWideRow111SpectrumPacked.chargedTicks])
    (by norm_num [secantWideRow111SpectrumPacked.chargedTicks])

#print axioms sprintSecantWideRow111

end UnifiedSievePilot
