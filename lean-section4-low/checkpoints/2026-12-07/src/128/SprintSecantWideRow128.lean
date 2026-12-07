import SprintFinitePaidScoreGap
import SprintSecantWideRow128OrdinaryAssembly
import SprintRow128SwitchedPrincipalPhysical
import SprintSecantWideRow128SpectrumFinal

namespace UnifiedSievePilot

open Real

theorem sprintSecantWideRow128 [ChenSections.GeneralizedRiemannHypothesis] {N : ℕ}
    (even : Even N) (left : (86 : ℝ) ≤ log (N : ℝ)) (right : log (N : ℝ) ≤ ((173 / 2) : ℝ)) :
    (3 / 10000 : ℝ) * sieveScale N < actualOrdinaryScore N - actualSwitchedScore N ∧ HasRepresentation N := by
  have positive : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at left)
  exact sprintFinite_actualGap_of_paidScores (by linarith only [left]) (by linarith only [right])
    (ordinarySecantWideRow128_score_GRH even left right)
    (sprintSecantRow128_diagonal (by norm_num at left ⊢; exact left) (by norm_num at right ⊢; exact right))
    (secantWideRow128Spectrum_row positive (by norm_num at left ⊢; exact left) (by norm_num at right ⊢; exact right))
    (by norm_num [secantWideRow128SpectrumPacked.chargedTicks])
    (by norm_num [secantWideRow128SpectrumPacked.chargedTicks])
    (by norm_num [secantWideRow128SpectrumPacked.chargedTicks])

#print axioms sprintSecantWideRow128

end UnifiedSievePilot
