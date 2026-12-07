import SprintFinitePaidScoreGap
import SprintSecantWideRow110OrdinaryAssembly
import SprintRow110SwitchedPrincipalPhysical
import SprintSecantWideRow110SpectrumFinal

namespace UnifiedSievePilot

open Real

theorem sprintSecantWideRow110 [ChenSections.GeneralizedRiemannHypothesis] {N : ℕ}
    (even : Even N) (left : (77 : ℝ) ≤ log (N : ℝ)) (right : log (N : ℝ) ≤ ((155 / 2) : ℝ)) :
    (3 / 10000 : ℝ) * sieveScale N < actualOrdinaryScore N - actualSwitchedScore N ∧ HasRepresentation N := by
  have positive : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at left)
  exact sprintFinite_actualGap_of_paidScores (by linarith only [left]) (by linarith only [right])
    (ordinarySecantWideRow110_score_GRH even left right)
    (sprintSecantRow110_diagonal (by norm_num at left ⊢; exact left) (by norm_num at right ⊢; exact right))
    (secantWideRow110Spectrum_row positive (by norm_num at left ⊢; exact left) (by norm_num at right ⊢; exact right))
    (by norm_num [secantWideRow110SpectrumPacked.chargedTicks])
    (by norm_num [secantWideRow110SpectrumPacked.chargedTicks])
    (by norm_num [secantWideRow110SpectrumPacked.chargedTicks])

#print axioms sprintSecantWideRow110

end UnifiedSievePilot
