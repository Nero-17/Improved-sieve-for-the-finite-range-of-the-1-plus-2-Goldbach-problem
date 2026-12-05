import SprintFinitePaidScoreGap
import SprintSecantWideRow103OrdinaryAssembly
import SprintRow103SwitchedPrincipalPhysical
import SprintSecantWideRow103SpectrumFinal

namespace UnifiedSievePilot

open Real

theorem sprintSecantWideRow103 [ChenSections.GeneralizedRiemannHypothesis] {N : ℕ}
    (even : Even N) (left : ((147 / 2) : ℝ) ≤ log (N : ℝ)) (right : log (N : ℝ) ≤ (74 : ℝ)) :
    (3 / 10000 : ℝ) * sieveScale N < actualOrdinaryScore N - actualSwitchedScore N ∧ HasRepresentation N := by
  have positive : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at left)
  exact sprintFinite_actualGap_of_paidScores (by linarith only [left]) (by linarith only [right])
    (ordinarySecantWideRow103_score_GRH even left right)
    (sprintSecantRow103_diagonal (by norm_num at left ⊢; exact left) (by norm_num at right ⊢; exact right))
    (secantWideRow103Spectrum_row positive (by norm_num at left ⊢; exact left) (by norm_num at right ⊢; exact right))
    (by norm_num [secantWideRow103SpectrumPacked.chargedTicks])
    (by norm_num [secantWideRow103SpectrumPacked.chargedTicks])
    (by norm_num [secantWideRow103SpectrumPacked.chargedTicks])

#print axioms sprintSecantWideRow103

end UnifiedSievePilot
