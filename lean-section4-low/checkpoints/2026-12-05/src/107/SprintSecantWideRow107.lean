import SprintFinitePaidScoreGap
import SprintSecantWideRow107OrdinaryAssembly
import SprintRow107SwitchedPrincipalPhysical
import SprintSecantWideRow107SpectrumFinal

namespace UnifiedSievePilot

open Real

theorem sprintSecantWideRow107 [ChenSections.GeneralizedRiemannHypothesis] {N : ℕ}
    (even : Even N) (left : ((151 / 2) : ℝ) ≤ log (N : ℝ)) (right : log (N : ℝ) ≤ (76 : ℝ)) :
    (3 / 10000 : ℝ) * sieveScale N < actualOrdinaryScore N - actualSwitchedScore N ∧ HasRepresentation N := by
  have positive : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at left)
  exact sprintFinite_actualGap_of_paidScores (by linarith only [left]) (by linarith only [right])
    (ordinarySecantWideRow107_score_GRH even left right)
    (sprintSecantRow107_diagonal (by norm_num at left ⊢; exact left) (by norm_num at right ⊢; exact right))
    (secantWideRow107Spectrum_row positive (by norm_num at left ⊢; exact left) (by norm_num at right ⊢; exact right))
    (by norm_num [secantWideRow107SpectrumPacked.chargedTicks])
    (by norm_num [secantWideRow107SpectrumPacked.chargedTicks])
    (by norm_num [secantWideRow107SpectrumPacked.chargedTicks])

#print axioms sprintSecantWideRow107

end UnifiedSievePilot
