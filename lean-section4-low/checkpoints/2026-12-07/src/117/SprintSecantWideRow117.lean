import SprintFinitePaidScoreGap
import SprintSecantWideRow117OrdinaryAssembly
import SprintRow117SwitchedPrincipalPhysical
import SprintSecantWideRow117SpectrumFinal

namespace UnifiedSievePilot

open Real

theorem sprintSecantWideRow117 [ChenSections.GeneralizedRiemannHypothesis] {N : ℕ}
    (even : Even N) (left : ((161 / 2) : ℝ) ≤ log (N : ℝ)) (right : log (N : ℝ) ≤ (81 : ℝ)) :
    (3 / 10000 : ℝ) * sieveScale N < actualOrdinaryScore N - actualSwitchedScore N ∧ HasRepresentation N := by
  have positive : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at left)
  exact sprintFinite_actualGap_of_paidScores (by linarith only [left]) (by linarith only [right])
    (ordinarySecantWideRow117_score_GRH even left right)
    (sprintSecantRow117_diagonal (by norm_num at left ⊢; exact left) (by norm_num at right ⊢; exact right))
    (secantWideRow117Spectrum_row positive (by norm_num at left ⊢; exact left) (by norm_num at right ⊢; exact right))
    (by norm_num [secantWideRow117SpectrumPacked.chargedTicks])
    (by norm_num [secantWideRow117SpectrumPacked.chargedTicks])
    (by norm_num [secantWideRow117SpectrumPacked.chargedTicks])

#print axioms sprintSecantWideRow117

end UnifiedSievePilot
