import SprintFinitePaidScoreGap
import SprintSecantWideRow130OrdinaryAssembly
import SprintRow130SwitchedPrincipalPhysical
import SprintSecantWideRow130SpectrumFinal

namespace UnifiedSievePilot

open Real

theorem sprintSecantWideRow130 [ChenSections.GeneralizedRiemannHypothesis] {N : ℕ}
    (even : Even N) (left : (87 : ℝ) ≤ log (N : ℝ)) (right : log (N : ℝ) ≤ ((175 / 2) : ℝ)) :
    (3 / 10000 : ℝ) * sieveScale N < actualOrdinaryScore N - actualSwitchedScore N ∧ HasRepresentation N := by
  have positive : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at left)
  exact sprintFinite_actualGap_of_paidScores (by linarith only [left]) (by linarith only [right])
    (ordinarySecantWideRow130_score_GRH even left right)
    (sprintSecantRow130_diagonal (by norm_num at left ⊢; exact left) (by norm_num at right ⊢; exact right))
    (secantWideRow130Spectrum_row positive (by norm_num at left ⊢; exact left) (by norm_num at right ⊢; exact right))
    (by norm_num [secantWideRow130SpectrumPacked.chargedTicks])
    (by norm_num [secantWideRow130SpectrumPacked.chargedTicks])
    (by norm_num [secantWideRow130SpectrumPacked.chargedTicks])

#print axioms sprintSecantWideRow130

end UnifiedSievePilot
