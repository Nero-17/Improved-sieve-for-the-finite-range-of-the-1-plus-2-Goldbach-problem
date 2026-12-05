import SprintFinitePaidScoreGap
import SprintSecantWideRow100OrdinaryAssembly
import SprintRow100SwitchedPrincipalPhysical
import SprintSecantWideRow100SpectrumFinal

namespace UnifiedSievePilot

open Real

theorem sprintSecantWideRow100 [ChenSections.GeneralizedRiemannHypothesis] {N : ℕ}
    (even : Even N) (left : (72 : ℝ) ≤ log (N : ℝ)) (right : log (N : ℝ) ≤ ((145 / 2) : ℝ)) :
    (3 / 10000 : ℝ) * sieveScale N < actualOrdinaryScore N - actualSwitchedScore N ∧ HasRepresentation N := by
  have positive : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at left)
  exact sprintFinite_actualGap_of_paidScores (by linarith only [left]) (by linarith only [right])
    (ordinarySecantWideRow100_score_GRH even left right)
    (sprintSecantRow100_diagonal (by norm_num at left ⊢; exact left) (by norm_num at right ⊢; exact right))
    (secantWideRow100Spectrum_row positive (by norm_num at left ⊢; exact left) (by norm_num at right ⊢; exact right))
    (by norm_num [secantWideRow100SpectrumPacked.chargedTicks])
    (by norm_num [secantWideRow100SpectrumPacked.chargedTicks])
    (by norm_num [secantWideRow100SpectrumPacked.chargedTicks])

#print axioms sprintSecantWideRow100

end UnifiedSievePilot
