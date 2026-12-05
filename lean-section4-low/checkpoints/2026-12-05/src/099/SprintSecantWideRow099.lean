import SprintFinitePaidScoreGap
import SprintSecantWideRow099OrdinaryAssembly
import SprintRow099SwitchedPrincipalPhysical
import SprintSecantWideRow099SpectrumFinal

namespace UnifiedSievePilot

open Real

theorem sprintSecantWideRow099 [ChenSections.GeneralizedRiemannHypothesis] {N : ℕ}
    (even : Even N) (left : ((143 / 2) : ℝ) ≤ log (N : ℝ)) (right : log (N : ℝ) ≤ (72 : ℝ)) :
    (3 / 10000 : ℝ) * sieveScale N < actualOrdinaryScore N - actualSwitchedScore N ∧ HasRepresentation N := by
  have positive : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at left)
  exact sprintFinite_actualGap_of_paidScores (by linarith only [left]) (by linarith only [right])
    (ordinarySecantWideRow099_score_GRH even left right)
    (sprintSecantRow099_diagonal (by norm_num at left ⊢; exact left) (by norm_num at right ⊢; exact right))
    (secantWideRow099Spectrum_row positive (by norm_num at left ⊢; exact left) (by norm_num at right ⊢; exact right))
    (by norm_num [secantWideRow099SpectrumPacked.chargedTicks])
    (by norm_num [secantWideRow099SpectrumPacked.chargedTicks])
    (by norm_num [secantWideRow099SpectrumPacked.chargedTicks])

#print axioms sprintSecantWideRow099

end UnifiedSievePilot
