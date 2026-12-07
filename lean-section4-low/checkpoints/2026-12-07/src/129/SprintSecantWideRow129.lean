import SprintFinitePaidScoreGap
import SprintSecantWideRow129OrdinaryAssembly
import SprintRow129SwitchedPrincipalPhysical
import SprintSecantWideRow129SpectrumFinal

namespace UnifiedSievePilot

open Real

theorem sprintSecantWideRow129 [ChenSections.GeneralizedRiemannHypothesis] {N : ℕ}
    (even : Even N) (left : ((173 / 2) : ℝ) ≤ log (N : ℝ)) (right : log (N : ℝ) ≤ (87 : ℝ)) :
    (3 / 10000 : ℝ) * sieveScale N < actualOrdinaryScore N - actualSwitchedScore N ∧ HasRepresentation N := by
  have positive : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at left)
  exact sprintFinite_actualGap_of_paidScores (by linarith only [left]) (by linarith only [right])
    (ordinarySecantWideRow129_score_GRH even left right)
    (sprintSecantRow129_diagonal (by norm_num at left ⊢; exact left) (by norm_num at right ⊢; exact right))
    (secantWideRow129Spectrum_row positive (by norm_num at left ⊢; exact left) (by norm_num at right ⊢; exact right))
    (by norm_num [secantWideRow129SpectrumPacked.chargedTicks])
    (by norm_num [secantWideRow129SpectrumPacked.chargedTicks])
    (by norm_num [secantWideRow129SpectrumPacked.chargedTicks])

#print axioms sprintSecantWideRow129

end UnifiedSievePilot
