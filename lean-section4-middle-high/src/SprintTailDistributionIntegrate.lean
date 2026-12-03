import SprintTailDistributionFiniteAverage
import SprintTailDistributionSignedIntegral
import SprintTailTerminalCombinedPrice
import SprintTailOrdinaryCutoffReciprocal

namespace UnifiedSievePilot

open Real Finset MeasureTheory ChenSections
open scoped Classical BigOperators

noncomputable section

theorem tailDistributionFiniteMass_all_present {N : ℕ} (tail : 280 ≤ log (N : ℝ)) :
    tailLastPrimeFinite ⊆ ordinaryPrimePrefix ⌊exp ((3 / 32) * log (N : ℝ))⌋₊ := by
  intro r member
  obtain ⟨bound, large, prime⟩ := mem_filter.mp member
  have zLarge := sprintTailOrdinaryCutoffExp_large (logCutoff := (3 / 32) * log (N : ℝ))
    (by linarith only [tail])
  have rBound : (r : ℝ) ≤ 251 := by exact_mod_cast (show r ≤ 251 by have smaller := mem_range.mp bound; omega)
  have inCutoff := (Nat.le_floor_iff (exp_pos _).le).mpr (rBound.trans ((by norm_num : (251 : ℝ) ≤ 10^11).trans zLarge))
  exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le inCutoff), by omega, prime⟩

theorem tailSignedRosserAPPoint_integrable {N : ℕ} (lengthPositive : 0 < log (N : ℝ)) (bases : Finset ℕ) :
    let coordinates := ordinaryPrimePrefix ⌊exp ((3 / 32) * log (N : ℝ))⌋₊
    Integrable (tailSignedRosserAPPoint N bases) (uniformLabelDraws coordinates) := by
  dsimp only
  let length := log (N : ℝ)
  let coordinates := ordinaryPrimePrefix ⌊exp ((3 / 32) * length)⌋₊
  let price := fun mark word => ordinaryWordSign word * ordinaryHeadAPError N (mark * word.prod) bases
  let root := fun sample => tailRosserTerminalValue .lower length (ordinaryUnmarkedLevel length)
    (sieveSample coordinates sample) (price 1)
  let marked := fun mark sample => tailRosserTerminalValue .upper length (ordinaryMarkedLevel length mark)
    (sieveSample coordinates sample) (price mark)
  let μ := uniformLabelDraws coordinates
  have rootIntegrable : Integrable root μ := tailRosserTerminalValue_integrable _ lengthPositive _ _
  have markedIntegrable (mark : ℕ) : Integrable (marked mark) μ :=
    tailRosserTerminalValue_integrable _ lengthPositive _ _
  have markSum : Integrable (fun sample => ∑ mark ∈ ordinaryPrunedLowMarkIndices N, marked mark sample) μ :=
    integrable_finsetSum _ (fun mark _ => markedIntegrable mark)
  exact rootIntegrable.sub (markSum.div_const (2 : ℝ))

/-- Integrate the pointwise price against the actual product-measure draws.
The finite last-prime mass is averaged before applying the anchor constant. -/
theorem tail_actual_AP_of_pointwise_terminal_envelope [GeneralizedRiemannHypothesis] {N : ℕ}
    (tail : 280 ≤ log (N : ℝ))
    (pointwise : let coordinates := ordinaryPrimePrefix ⌊exp ((3 / 32) * log (N : ℝ))⌋₊;
      ∀ᵐ points ∂uniformLabelDraws coordinates,
        |tailSignedRosserAPPoint N ∅ points| ≤
          sprintTailTerminalMainPrice N (tailDistributionFiniteMass coordinates points) +
            sprintTailTerminalSecondaryPrice (log (N : ℝ))) :
    let coordinates := ordinaryPrimePrefix ⌊exp ((3 / 32) * log (N : ℝ))⌋₊
    let averagedMass := ∫ points, tailDistributionFiniteMass coordinates points ∂uniformLabelDraws coordinates
    0 ≤ averagedMass ∧ averagedMass ≤ 0.003104 ∧
      |sprintTailSignedOrdinaryAPError N ∅| ≤ sprintTailTerminalMainPrice N averagedMass +
        sprintTailTerminalSecondaryPrice (log (N : ℝ)) := by
  dsimp only at pointwise ⊢
  let length := log (N : ℝ)
  let coordinates := ordinaryPrimePrefix ⌊exp ((3 / 32) * length)⌋₊
  let μ := uniformLabelDraws coordinates
  letI : IsProbabilityMeasure μ := uniformLabelDraws_probability coordinates
  let mass := tailDistributionFiniteMass coordinates
  let short := sprintTailTerminalSmallPrimeShape sprintTailTerminalEffective length
  let constant := 0.000162 * sprintTailTerminalLargePrimeShape length +
    sprintTailTerminalSingletonShape sprintTailTerminalEffective length
  let multiplier : ℝ := (5 / 2) * sqrt (N : ℝ) *
    (1.06 * ((50 / 193) * sprintTailTerminalEffective * length)) * exp (sprintTailTerminalEffective * length)
  let additional := sprintTailTerminalSecondaryPrice length
  have lengthPositive : 0 < log (N : ℝ) := by linarith only [tail]
  obtain ⟨massIntegrable, massUpper⟩ := tailDistributionFiniteMass_average (tailDistributionFiniteMass_all_present tail)
  have massNonneg : 0 ≤ ∫ points, mass points ∂μ := integral_nonneg (fun points => tailDistributionFiniteMass_nonneg points)
  refine ⟨massNonneg, massUpper, ?_⟩
  have actualIntegrable := tailSignedRosserAPPoint_integrable lengthPositive (∅ : Finset ℕ)
  have partIntegrable : Integrable (fun points => mass points * short + constant) μ :=
    (massIntegrable.mul_const short).add (integrable_const constant)
  have capIntegrable : Integrable (fun points => multiplier * (mass points * short + constant) + additional) μ :=
    (partIntegrable.const_mul multiplier).add (integrable_const additional)
  have averageCap : (∫ points, multiplier * (mass points * short + constant) + additional ∂μ) =
      multiplier * ((∫ points, mass points ∂μ) * short + constant) + additional := by
    rw [integral_add (partIntegrable.const_mul multiplier) (integrable_const additional), integral_const_mul,
      integral_add (massIntegrable.mul_const short) (integrable_const constant), integral_mul_const]
    simp [mass, μ, coordinates, length]
  have rewrittenCap : (∫ points, multiplier * (mass points * short + constant) + additional ∂μ) =
      sprintTailTerminalMainPrice N (∫ points, mass points ∂μ) + sprintTailTerminalSecondaryPrice length := by
    rw [averageCap]
    unfold multiplier short constant additional sprintTailTerminalMainPrice length
    ring
  have physicalEq : sprintTailSignedOrdinaryAPError N ∅ = ∫ points, tailSignedRosserAPPoint N ∅ points ∂μ :=
    tail_signedRosserAPError_eq_integral lengthPositive (∅ : Finset ℕ)
  rw [physicalEq]
  have triangle : |∫ points, tailSignedRosserAPPoint N ∅ points ∂μ| ≤
      ∫ points, |tailSignedRosserAPPoint N ∅ points| ∂μ := by
    simpa only [Real.norm_eq_abs] using (norm_integral_le_integral_norm (tailSignedRosserAPPoint N ∅) (μ := μ))
  refine triangle.trans ((integral_mono_ae actualIntegrable.abs capIntegrable ?_).trans_eq rewrittenCap)
  filter_upwards [pointwise] with points bounded
  change |tailSignedRosserAPPoint N ∅ points| ≤ multiplier * (mass points * short + constant) + additional
  unfold sprintTailTerminalMainPrice at bounded
  dsimp [multiplier, mass, short, constant, additional, length, coordinates] at bounded ⊢
  convert bounded using 1 <;> ring

#print axioms tail_actual_AP_of_pointwise_terminal_envelope

end
end UnifiedSievePilot
