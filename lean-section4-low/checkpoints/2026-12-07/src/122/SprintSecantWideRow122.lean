import SprintFinitePaidScoreGap
import SprintSecantWideRow122OrdinaryAssembly
import SprintRow122SwitchedPrincipalPhysical
import SprintSecantWideRow122SpectrumFinal

namespace UnifiedSievePilot

open Real

theorem sprintSecantWideRow122 [ChenSections.GeneralizedRiemannHypothesis] {N : ℕ}
    (even : Even N) (left : (83 : ℝ) ≤ log (N : ℝ)) (right : log (N : ℝ) ≤ ((167 / 2) : ℝ)) :
    (3 / 10000 : ℝ) * sieveScale N < actualOrdinaryScore N - actualSwitchedScore N ∧ HasRepresentation N := by
  have positive : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at left)
  exact sprintFinite_actualGap_of_paidScores (by linarith only [left]) (by linarith only [right])
    (ordinarySecantWideRow122_score_GRH even left right)
    (sprintSecantRow122_diagonal (by norm_num at left ⊢; exact left) (by norm_num at right ⊢; exact right))
    (secantWideRow122Spectrum_row positive (by norm_num at left ⊢; exact left) (by norm_num at right ⊢; exact right))
    (by norm_num [secantWideRow122SpectrumPacked.chargedTicks])
    (by norm_num [secantWideRow122SpectrumPacked.chargedTicks])
    (by norm_num [secantWideRow122SpectrumPacked.chargedTicks])

#print axioms sprintSecantWideRow122

end UnifiedSievePilot
