import SprintFinitePaidScoreGap
import SprintSecantWideRow097OrdinaryAssembly
import SprintRow097SwitchedPrincipalPhysical
import SprintSecantWideRow097SpectrumFinal

namespace UnifiedSievePilot

open Real

theorem sprintSecantWideRow097 [ChenSections.GeneralizedRiemannHypothesis] {N : ℕ}
    (even : Even N) (left : ((141 / 2) : ℝ) ≤ log (N : ℝ)) (right : log (N : ℝ) ≤ (71 : ℝ)) :
    (3 / 10000 : ℝ) * sieveScale N < actualOrdinaryScore N - actualSwitchedScore N ∧ HasRepresentation N := by
  have positive : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at left)
  exact sprintFinite_actualGap_of_paidScores (by linarith only [left]) (by linarith only [right])
    (ordinarySecantWideRow097_score_GRH even left right)
    (sprintSecantRow097_diagonal (by norm_num at left ⊢; exact left) (by norm_num at right ⊢; exact right))
    (secantWideRow097Spectrum_row positive (by norm_num at left ⊢; exact left) (by norm_num at right ⊢; exact right))
    (by norm_num [secantWideRow097SpectrumPacked.chargedTicks])
    (by norm_num [secantWideRow097SpectrumPacked.chargedTicks])
    (by norm_num [secantWideRow097SpectrumPacked.chargedTicks])

#print axioms sprintSecantWideRow097

end UnifiedSievePilot
