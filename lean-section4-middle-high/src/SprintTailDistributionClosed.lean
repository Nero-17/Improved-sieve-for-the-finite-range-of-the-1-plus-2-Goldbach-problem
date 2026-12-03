import SprintTailDistributionPointwiseEnvelope
import SprintTailDistributionIntegrate

namespace UnifiedSievePilot

open Finset Real ChenSections MeasureTheory

/-- The late physical range under the manuscript's explicit GRH input. -/
theorem sprintTail_range_margin_closed [GeneralizedRiemannHypothesis] : SprintRangeMargin 280 4600 := by
  let averagedMass (N : ℕ) : ℝ :=
    let coordinates := ordinaryPrimePrefix ⌊exp ((3 / 32) * log (N : ℝ))⌋₊
    ∫ points, tailDistributionFiniteMass coordinates points ∂uniformLabelDraws coordinates
  apply sprintTail_range_margin_of_raw_terminal_AP (∅ : Finset ℕ) (by simp) (by simp) averagedMass
  intro N even tail upper
  apply tail_actual_AP_of_pointwise_terminal_envelope tail
  filter_upwards [ordinaryDraws_unit_ae (ordinaryPrimePrefix ⌊exp ((3 / 32) * log (N : ℝ))⌋₊)] with points unit
  exact tailDistributionPointwiseEnvelope tail even points unit

#print axioms sprintTail_range_margin_closed

/-- The dimensionless bound for the actual signed ordinary distribution uses
the actual sieve scale and remains valid throughout the late range. -/
theorem sprintTail_actual_weighted_AP_le [GeneralizedRiemannHypothesis] {N : ℕ}
    (even : Even N) (tail : 280 ≤ log (N : ℝ)) :
    log (N : ℝ) * exp (0.0015 * (log (N : ℝ) - 108)) *
      |sprintTailSignedOrdinaryAPError N ∅| ≤ 1.183 * sieveScale N := by
  have pointwise : let coordinates := ordinaryPrimePrefix ⌊exp ((3 / 32) * log (N : ℝ))⌋₊;
      ∀ᵐ points ∂uniformLabelDraws coordinates,
        |tailSignedRosserAPPoint N ∅ points| ≤
          sprintTailTerminalMainPrice N (tailDistributionFiniteMass coordinates points) +
            sprintTailTerminalSecondaryPrice (log (N : ℝ)) := by
    dsimp only
    filter_upwards [ordinaryDraws_unit_ae (ordinaryPrimePrefix ⌊exp ((3 / 32) * log (N : ℝ))⌋₊)] with points unit
    exact tailDistributionPointwiseEnvelope tail even points unit
  obtain ⟨nonnegative, upper, raw⟩ := tail_actual_AP_of_pointwise_terminal_envelope tail pointwise
  exact sprintTailTerminal_weighted_error_le tail nonnegative upper raw

#print axioms sprintTail_actual_weighted_AP_le

end UnifiedSievePilot
