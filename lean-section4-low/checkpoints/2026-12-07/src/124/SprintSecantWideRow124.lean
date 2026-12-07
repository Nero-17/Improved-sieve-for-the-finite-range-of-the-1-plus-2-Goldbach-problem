import SprintFinitePaidScoreGap
import SprintSecantWideRow124OrdinaryAssembly
import SprintRow124SwitchedPrincipalPhysical
import SprintSecantWideRow124SpectrumFinal

namespace UnifiedSievePilot

open Real

theorem sprintSecantWideRow124 [ChenSections.GeneralizedRiemannHypothesis] {N : ℕ}
    (even : Even N) (left : (84 : ℝ) ≤ log (N : ℝ)) (right : log (N : ℝ) ≤ ((169 / 2) : ℝ)) :
    (3 / 10000 : ℝ) * sieveScale N < actualOrdinaryScore N - actualSwitchedScore N ∧ HasRepresentation N := by
  have positive : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at left)
  exact sprintFinite_actualGap_of_paidScores (by linarith only [left]) (by linarith only [right])
    (ordinarySecantWideRow124_score_GRH even left right)
    (sprintSecantRow124_diagonal (by norm_num at left ⊢; exact left) (by norm_num at right ⊢; exact right))
    (secantWideRow124Spectrum_row positive (by norm_num at left ⊢; exact left) (by norm_num at right ⊢; exact right))
    (by norm_num [secantWideRow124SpectrumPacked.chargedTicks])
    (by norm_num [secantWideRow124SpectrumPacked.chargedTicks])
    (by norm_num [secantWideRow124SpectrumPacked.chargedTicks])

#print axioms sprintSecantWideRow124

end UnifiedSievePilot
