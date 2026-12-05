import SprintFinitePaidScoreGap
import SprintSecantWideRow102OrdinaryAssembly
import SprintRow102SwitchedPrincipalPhysical
import SprintSecantWideRow102SpectrumFinal

namespace UnifiedSievePilot

open Real

theorem sprintSecantWideRow102 [ChenSections.GeneralizedRiemannHypothesis] {N : ℕ}
    (even : Even N) (left : (73 : ℝ) ≤ log (N : ℝ)) (right : log (N : ℝ) ≤ ((147 / 2) : ℝ)) :
    (3 / 10000 : ℝ) * sieveScale N < actualOrdinaryScore N - actualSwitchedScore N ∧ HasRepresentation N := by
  have positive : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at left)
  exact sprintFinite_actualGap_of_paidScores (by linarith only [left]) (by linarith only [right])
    (ordinarySecantWideRow102_score_GRH even left right)
    (sprintSecantRow102_diagonal (by norm_num at left ⊢; exact left) (by norm_num at right ⊢; exact right))
    (secantWideRow102Spectrum_row positive (by norm_num at left ⊢; exact left) (by norm_num at right ⊢; exact right))
    (by norm_num [secantWideRow102SpectrumPacked.chargedTicks])
    (by norm_num [secantWideRow102SpectrumPacked.chargedTicks])
    (by norm_num [secantWideRow102SpectrumPacked.chargedTicks])

#print axioms sprintSecantWideRow102

end UnifiedSievePilot
