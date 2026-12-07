import SprintFinitePaidScoreGap
import SprintSecantWideRow134OrdinaryAssembly
import SprintRow134SwitchedPrincipalPhysical
import SprintSecantWideRow134SpectrumFinal

namespace UnifiedSievePilot

open Real

theorem sprintSecantWideRow134 [ChenSections.GeneralizedRiemannHypothesis] {N : ℕ}
    (even : Even N) (left : (89 : ℝ) ≤ log (N : ℝ)) (right : log (N : ℝ) ≤ ((179 / 2) : ℝ)) :
    (3 / 10000 : ℝ) * sieveScale N < actualOrdinaryScore N - actualSwitchedScore N ∧ HasRepresentation N := by
  have positive : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at left)
  exact sprintFinite_actualGap_of_paidScores (by linarith only [left]) (by linarith only [right])
    (ordinarySecantWideRow134_score_GRH even left right)
    (sprintSecantRow134_diagonal (by norm_num at left ⊢; exact left) (by norm_num at right ⊢; exact right))
    (secantWideRow134Spectrum_row positive (by norm_num at left ⊢; exact left) (by norm_num at right ⊢; exact right))
    (by norm_num [secantWideRow134SpectrumPacked.chargedTicks])
    (by norm_num [secantWideRow134SpectrumPacked.chargedTicks])
    (by norm_num [secantWideRow134SpectrumPacked.chargedTicks])

#print axioms sprintSecantWideRow134

end UnifiedSievePilot
