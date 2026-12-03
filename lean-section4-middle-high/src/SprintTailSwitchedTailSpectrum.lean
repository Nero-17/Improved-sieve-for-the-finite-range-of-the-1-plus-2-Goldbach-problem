import SprintTailSwitchedPhysicalSpectrum
import SprintTailSwitchedGSeven
import SprintTailSwitchedVolume

namespace UnifiedSievePilot

open Real ChenSections ChenSections.MiddleRevised

/-- The actual switched nonprincipal score at the current tail radius,
with every volume and Selberg mass charge supplied by the checked sieve. -/
theorem sprintTailSwitched_spectralPart_le [GeneralizedRiemannHypothesis] {N : ℕ}
    (tail : 280 ≤ log (N : ℝ)) :
    let length := log (N : ℝ)
    let radius := ⌊switchedRadius length⌋₊
    let lower := (by norm_num : (90 : ℝ) ≤ 280).trans tail
    ‖sprintTailSwitchedLegacySpectralPart lower radius‖ ≤
      (sprintSwitchedRadiusFactor ^ 2 * sprintTailPreviousSpectrum length) *
        (ordinaryHeadVolume N * switchedPilotTailScale N) := by
  apply sprintTailSwitched_spectralPart_le_of_normalizers tail _ (sprintTailSwitched_actualGSeven_lower tail)
  dsimp only
  have lengthPos : 0 < (3 / 32 : ℝ) * log (N : ℝ) := by linarith only [tail]
  refine (div_le_div_of_nonneg_right ?_ lengthPos.le).trans (sprintTailSwitched_allActiveVolume_lower tail)
  apply mul_le_mul_of_nonneg_left _
    (mul_nonneg (mul_nonneg (by norm_num) (exp_pos _).le) Manuscript.oddPrime_product_pos.le)
  exact sub_le_sub_left (le_max_right _ _) _

#print axioms sprintTailSwitched_spectralPart_le

end UnifiedSievePilot
