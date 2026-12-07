import SprintFinitePaidScoreGap
import SprintSecantWideRow135OrdinaryAssembly
import SprintRow135SwitchedPrincipalPhysical
import SprintSecantWideRow135SpectrumFinal

namespace UnifiedSievePilot

open Real

theorem sprintSecantWideRow135 [ChenSections.GeneralizedRiemannHypothesis] {N : ℕ}
    (even : Even N) (left : ((179 / 2) : ℝ) ≤ log (N : ℝ)) (right : log (N : ℝ) ≤ (90 : ℝ)) :
    (3 / 10000 : ℝ) * sieveScale N < actualOrdinaryScore N - actualSwitchedScore N ∧ HasRepresentation N := by
  have positive : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at left)
  exact sprintFinite_actualGap_of_paidScores (by linarith only [left]) (by linarith only [right])
    (ordinarySecantWideRow135_score_GRH even left right)
    (sprintSecantRow135_diagonal (by norm_num at left ⊢; exact left) (by norm_num at right ⊢; exact right))
    (secantWideRow135Spectrum_row positive (by norm_num at left ⊢; exact left) (by norm_num at right ⊢; exact right))
    (by norm_num [secantWideRow135SpectrumPacked.chargedTicks])
    (by norm_num [secantWideRow135SpectrumPacked.chargedTicks])
    (by norm_num [secantWideRow135SpectrumPacked.chargedTicks])

#print axioms sprintSecantWideRow135

end UnifiedSievePilot
