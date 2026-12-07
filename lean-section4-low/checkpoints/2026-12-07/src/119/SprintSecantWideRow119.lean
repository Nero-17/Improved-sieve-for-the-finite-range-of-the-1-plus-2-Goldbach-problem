import SprintFinitePaidScoreGap
import SprintSecantWideRow119OrdinaryAssembly
import SprintRow119SwitchedPrincipalPhysical
import SprintSecantWideRow119SpectrumFinal

namespace UnifiedSievePilot

open Real

theorem sprintSecantWideRow119 [ChenSections.GeneralizedRiemannHypothesis] {N : ℕ}
    (even : Even N) (left : ((163 / 2) : ℝ) ≤ log (N : ℝ)) (right : log (N : ℝ) ≤ (82 : ℝ)) :
    (3 / 10000 : ℝ) * sieveScale N < actualOrdinaryScore N - actualSwitchedScore N ∧ HasRepresentation N := by
  have positive : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at left)
  exact sprintFinite_actualGap_of_paidScores (by linarith only [left]) (by linarith only [right])
    (ordinarySecantWideRow119_score_GRH even left right)
    (sprintSecantRow119_diagonal (by norm_num at left ⊢; exact left) (by norm_num at right ⊢; exact right))
    (secantWideRow119Spectrum_row positive (by norm_num at left ⊢; exact left) (by norm_num at right ⊢; exact right))
    (by norm_num [secantWideRow119SpectrumPacked.chargedTicks])
    (by norm_num [secantWideRow119SpectrumPacked.chargedTicks])
    (by norm_num [secantWideRow119SpectrumPacked.chargedTicks])

#print axioms sprintSecantWideRow119

end UnifiedSievePilot
