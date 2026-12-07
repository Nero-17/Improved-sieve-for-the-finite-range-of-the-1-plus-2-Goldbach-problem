import SprintFinitePaidScoreGap
import SprintSecantWideRow112OrdinaryAssembly
import SprintRow112SwitchedPrincipalPhysical
import SprintSecantWideRow112SpectrumFinal

namespace UnifiedSievePilot

open Real

theorem sprintSecantWideRow112 [ChenSections.GeneralizedRiemannHypothesis] {N : ℕ}
    (even : Even N) (left : (78 : ℝ) ≤ log (N : ℝ)) (right : log (N : ℝ) ≤ ((157 / 2) : ℝ)) :
    (3 / 10000 : ℝ) * sieveScale N < actualOrdinaryScore N - actualSwitchedScore N ∧ HasRepresentation N := by
  have positive : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at left)
  exact sprintFinite_actualGap_of_paidScores (by linarith only [left]) (by linarith only [right])
    (ordinarySecantWideRow112_score_GRH even left right)
    (sprintSecantRow112_diagonal (by norm_num at left ⊢; exact left) (by norm_num at right ⊢; exact right))
    (secantWideRow112Spectrum_row positive (by norm_num at left ⊢; exact left) (by norm_num at right ⊢; exact right))
    (by norm_num [secantWideRow112SpectrumPacked.chargedTicks])
    (by norm_num [secantWideRow112SpectrumPacked.chargedTicks])
    (by norm_num [secantWideRow112SpectrumPacked.chargedTicks])

#print axioms sprintSecantWideRow112

end UnifiedSievePilot
