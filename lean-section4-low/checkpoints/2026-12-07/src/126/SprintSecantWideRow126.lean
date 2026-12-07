import SprintFinitePaidScoreGap
import SprintSecantWideRow126OrdinaryAssembly
import SprintRow126SwitchedPrincipalPhysical
import SprintSecantWideRow126SpectrumFinal

namespace UnifiedSievePilot

open Real

theorem sprintSecantWideRow126 [ChenSections.GeneralizedRiemannHypothesis] {N : ℕ}
    (even : Even N) (left : (85 : ℝ) ≤ log (N : ℝ)) (right : log (N : ℝ) ≤ ((171 / 2) : ℝ)) :
    (3 / 10000 : ℝ) * sieveScale N < actualOrdinaryScore N - actualSwitchedScore N ∧ HasRepresentation N := by
  have positive : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at left)
  exact sprintFinite_actualGap_of_paidScores (by linarith only [left]) (by linarith only [right])
    (ordinarySecantWideRow126_score_GRH even left right)
    (sprintSecantRow126_diagonal (by norm_num at left ⊢; exact left) (by norm_num at right ⊢; exact right))
    (secantWideRow126Spectrum_row positive (by norm_num at left ⊢; exact left) (by norm_num at right ⊢; exact right))
    (by norm_num [secantWideRow126SpectrumPacked.chargedTicks])
    (by norm_num [secantWideRow126SpectrumPacked.chargedTicks])
    (by norm_num [secantWideRow126SpectrumPacked.chargedTicks])

#print axioms sprintSecantWideRow126

end UnifiedSievePilot
