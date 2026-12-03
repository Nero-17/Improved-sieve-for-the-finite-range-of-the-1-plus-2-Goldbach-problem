import SprintCentralOrdinaryLateSecondary
import SprintTailDistributionIntegrate
import SprintCentralOrdinaryLateCountClosed

namespace UnifiedSievePilot

open Finset MeasureTheory Real ChenSections

noncomputable section

private def centralLateColumnPoint (N mark : ℕ) (parity : OrdinaryParity) (level : ℝ)
    (points : ↥(ordinaryPrimePrefix ⌊exp ((3 / 32) * log (N : ℝ))⌋₊) → ℝ) : ℝ :=
  tailRosserTerminalValue parity (log (N : ℝ)) level
    (sieveSample (ordinaryPrimePrefix ⌊exp ((3 / 32) * log (N : ℝ))⌋₊) points)
    (fun word => ordinaryWordSign word * ordinaryHeadAPError N (mark * word.prod) ordinaryPilotPruningBases)

/-- Put the absolute value inside each column integral before summing the
physical marked errors. -/
def centralLateAbsoluteColumns (N : ℕ)
    (points : ↥(ordinaryPrimePrefix ⌊exp ((3 / 32) * log (N : ℝ))⌋₊) → ℝ) : ℝ :=
  |centralLateColumnPoint N 1 .lower (ordinaryUnmarkedLevel (log (N : ℝ))) points| +
    (∑ mark ∈ ordinaryPrunedLowMarkIndices N,
      |centralLateColumnPoint N mark .upper (ordinaryMarkedLevel (log (N : ℝ)) mark) points|) / 2

private theorem centralLateAbsoluteColumns_integral {N : ℕ} (positive : 0 < log (N : ℝ)) :
    let coordinates := ordinaryPrimePrefix ⌊exp ((3 / 32) * log (N : ℝ))⌋₊
    Integrable (centralLateAbsoluteColumns N) (uniformLabelDraws coordinates) ∧
      |centralSignedOrdinaryAPError N| ≤
        ∫ points, centralLateAbsoluteColumns N points ∂uniformLabelDraws coordinates := by
  let length := log (N : ℝ)
  let coordinates := ordinaryPrimePrefix ⌊exp ((3 / 32) * length)⌋₊
  let draws := uniformLabelDraws coordinates
  let root := centralLateColumnPoint N 1 .lower (ordinaryUnmarkedLevel length)
  let marked := fun mark => centralLateColumnPoint N mark .upper (ordinaryMarkedLevel length mark)
  let indices := ordinaryPrunedLowMarkIndices N
  have columnIntegrable (mark : ℕ) (parity : OrdinaryParity) (level : ℝ) :
      Integrable (centralLateColumnPoint N mark parity level) draws :=
    tailRosserTerminalValue_integrable _ positive _ _
  have rootIntegrable : Integrable root draws := columnIntegrable 1 .lower _
  have markedIntegrable (mark : ℕ) : Integrable (marked mark) draws := columnIntegrable mark .upper _
  have markedSumIntegrable : Integrable (fun points => ∑ mark ∈ indices, |marked mark points|) draws :=
    integrable_finsetSum _ (fun mark _ => (markedIntegrable mark).abs)
  refine ⟨rootIntegrable.abs.add (markedSumIntegrable.div_const 2), ?_⟩
  have columnBound (mark : ℕ) (parity : OrdinaryParity) (level : ℝ) :
      |ordinaryRosserAPError N mark ordinaryPilotPruningBases coordinates parity level| ≤
        ∫ points, |centralLateColumnPoint N mark parity level points| ∂draws := by
    have columnEq : ordinaryRosserAPError N mark ordinaryPilotPruningBases coordinates parity level =
        ∫ points, centralLateColumnPoint N mark parity level points ∂draws :=
      ordinaryRosserAPError_eq_integral_terminalBlocks positive ordinaryPilotPruningBases coordinates parity level
    rw [columnEq]
    simpa only [Real.norm_eq_abs] using
      (norm_integral_le_integral_norm (centralLateColumnPoint N mark parity level) (μ := draws))
  have rootBound : |centralOrdinaryRootAPError N ordinaryPilotPruningBases| ≤
      ∫ points, |root points| ∂draws := columnBound 1 .lower _
  have markedBound (mark : ℕ) : centralOrdinaryLowMarkAPError N mark ordinaryPilotPruningBases ≤
      ∫ points, |marked mark points| ∂draws := columnBound mark .upper _
  let charge := (∑ mark ∈ indices, centralOrdinaryLowMarkAPError N mark ordinaryPilotPruningBases) / 2
  have chargeNonnegative : 0 ≤ charge :=
    div_nonneg (sum_nonneg (fun mark _ => abs_nonneg _)) (by norm_num)
  have triangle : |centralSignedOrdinaryAPError N| ≤
      |centralOrdinaryRootAPError N ordinaryPilotPruningBases| + charge := by
    change |centralOrdinaryRootAPError N ordinaryPilotPruningBases - charge| ≤ _
    simpa only [sub_eq_add_neg, abs_neg, abs_of_nonneg chargeNonnegative] using
      abs_add_le (centralOrdinaryRootAPError N ordinaryPilotPruningBases) (-charge)
  change |centralSignedOrdinaryAPError N| ≤
    ∫ points, |root points| + (∑ mark ∈ indices, |marked mark points|) / 2 ∂draws
  rw [integral_add rootIntegrable.abs (markedSumIntegrable.div_const 2), integral_div,
    integral_finsetSum _ (fun mark _ => (markedIntegrable mark).abs)]
  exact triangle.trans (add_le_add rootBound (div_le_div_of_nonneg_right
    (sum_le_sum (fun mark _ => markedBound mark)) (by norm_num)))

/-- Integrate a pointwise envelope for the actual signed progression sum.
The averaging measure and the pruning bases are those in the physical sieve. -/
theorem centralOrdinaryLate_signed_of_pointwise [GeneralizedRiemannHypothesis] {N : ℕ}
    (lower : 108 ≤ log (N : ℝ)) (upper : log (N : ℝ) ≤ 285)
    (sampleMass : (↥(ordinaryPrimePrefix ⌊exp ((3 / 32) * log (N : ℝ))⌋₊) → ℝ) → ℝ)
    (integrable : Integrable sampleMass (uniformLabelDraws _))
    (nonnegative : ∀ᵐ points ∂uniformLabelDraws _, 0 ≤ sampleMass points)
    (averageUpper : ∫ points, sampleMass points ∂uniformLabelDraws _ ≤ centralOrdinaryLateMass (log (N : ℝ)))
    (pointwise : ∀ᵐ points ∂uniformLabelDraws _,
      centralLateAbsoluteColumns N points ≤ centralOrdinaryLateMain N (sampleMass points) +
        (centralOrdinaryLateBaseline N + sprintTailTerminalSecondaryPrice (log (N : ℝ)))) :
    -(1.157 * exp (-0.0007 * (log (N : ℝ) - 108)) / log (N : ℝ) * sieveScale N) ≤
      centralSignedOrdinaryAPError N := by
  let length := log (N : ℝ)
  let coordinates := ordinaryPrimePrefix ⌊exp ((3 / 32) * length)⌋₊
  let draws := uniformLabelDraws coordinates
  letI : IsProbabilityMeasure draws := uniformLabelDraws_probability coordinates
  let multiplier := (5 / 2 : ℝ) * sqrt (N : ℝ) * ((50 / 193) * centralOrdinaryLateEffective * length) *
    exp (centralOrdinaryLateEffective * length)
  let secondary := centralOrdinaryLateBaseline N + sprintTailTerminalSecondaryPrice length
  have lengthPositive : 0 < length := by linarith only [lower]
  have effectivePositive : 0 ≤ centralOrdinaryLateEffective := by norm_num [centralOrdinaryLateEffective]
  have multiplierNonnegative : 0 ≤ multiplier := by unfold multiplier; positivity
  have budgetIntegrable : Integrable (fun points => multiplier * sampleMass points + secondary) draws :=
    (integrable.const_mul multiplier).add (integrable_const secondary)
  obtain ⟨actualIntegrable, triangle⟩ := centralLateAbsoluteColumns_integral (N := N) lengthPositive
  have averageBound : (∫ points, multiplier * sampleMass points + secondary ∂draws) ≤
      centralOrdinaryLateMain N (centralOrdinaryLateMass length) + secondary := by
    rw [integral_add (integrable.const_mul multiplier) (integrable_const secondary), integral_const_mul]
    have univ : draws.real Set.univ = 1 := by simp
    rw [integral_const, univ, one_smul]
    exact add_le_add (mul_le_mul_of_nonneg_left averageUpper multiplierNonnegative) le_rfl
  have raw := triangle.trans ((integral_mono_ae actualIntegrable budgetIntegrable pointwise).trans averageBound)
  have massNonnegative := (integral_nonneg_of_ae nonnegative).trans averageUpper
  exact centralOrdinaryLate_signed_of_raw lower upper massNonnegative raw
    (centralOrdinaryLate_secondary_normalized_le lower upper)

private theorem centralLate_childMass_nonnegative (last : ℕ) :
    0 ≤ sprintTailTerminalChildMass (tailLastPrimeChildren last) := by
  unfold sprintTailTerminalChildMass
  apply add_nonneg (abs_nonneg _)
  apply sum_nonneg
  intro p member
  have large : (11 : ℝ) ≤ p := by exact_mod_cast (mem_filter.mp member).2.1
  unfold ordinaryPrimeDensity
  exact sub_nonneg.mpr ((div_le_one (by linarith only [large])).mpr (by linarith only [large]))

set_option maxRecDepth 2000 in
/-- Apply the independently verified physical counts before integrating the
actual pointwise terminal progression error. -/
theorem centralOrdinaryLate_signed_of_testedCount [GeneralizedRiemannHypothesis] {N : ℕ}
    (lower : 108 ≤ log (N : ℝ)) (upper : log (N : ℝ) ≤ 285)
    (rawPointwise :
      let length := log (N : ℝ)
      let coordinates := ordinaryPrimePrefix ⌊exp ((3 / 32) * length)⌋₊
      ∀ points : ↥coordinates → ℝ,
        let sample := sieveSample coordinates points
        (∀ p, 0 ≤ sample p ∧ sample p ≤ 1) →
        centralLateAbsoluteColumns N points ≤
          ((5 / 2 : ℝ) * sqrt (N : ℝ) * ((50 / 193) * centralOrdinaryLateEffective * length)) *
            (∑ p ∈ coordinates,
              tailDistributionAllCount N p sample * sprintTailTerminalChildMass (tailLastPrimeChildren p)) +
              (centralOrdinaryLateBaseline N + sprintTailTerminalSecondaryPrice length)) :
    -(1.157 * exp (-0.0007 * (log (N : ℝ) - 108)) / log (N : ℝ) * sieveScale N) ≤
      centralSignedOrdinaryAPError N := by
  let length := log (N : ℝ)
  let coordinates := ordinaryPrimePrefix ⌊exp ((3 / 32) * length)⌋₊
  let draws := uniformLabelDraws coordinates
  let sampleMass := centralOrdinaryLateSampledTotal coordinates length
  let multiplier := (5 / 2 : ℝ) * sqrt (N : ℝ) * ((50 / 193) * centralOrdinaryLateEffective * length)
  have lengthPositive : 0 < length := by linarith only [lower]
  have effectivePositive : 0 ≤ centralOrdinaryLateEffective := by norm_num [centralOrdinaryLateEffective]
  have multiplierNonnegative : 0 ≤ multiplier := by unfold multiplier; positivity
  obtain ⟨integrable, average⟩ := centralOrdinary_late_allCount_average (length := length) lower
  have averages : ∫ points, sampleMass points ∂draws ≤ centralOrdinaryLateMass length := average
  have countNonnegative (points : ↥coordinates → ℝ) :
      0 ≤ ∑ p ∈ coordinates, tailDistributionAllCount N p (sieveSample coordinates points) *
          sprintTailTerminalChildMass (tailLastPrimeChildren p) := by
    apply sum_nonneg
    intro p _
    exact mul_nonneg (by unfold tailDistributionAllCount; positivity) (centralLate_childMass_nonnegative p)
  have sampleNonnegative : ∀ᵐ points ∂draws, 0 ≤ sampleMass points := by
    refine (ordinaryDraws_unit_ae coordinates).mono ?_
    intro points unit
    have bound := (countNonnegative points).trans (centralOrdinary_late_allCount_actual (N := N) lower upper points unit)
    exact nonneg_of_mul_nonneg_right bound (exp_pos _)
  have actualBound : ∀ᵐ points ∂draws,
      centralLateAbsoluteColumns N points ≤ centralOrdinaryLateMain N (sampleMass points) +
        (centralOrdinaryLateBaseline N + sprintTailTerminalSecondaryPrice length) := by
    refine (ordinaryDraws_unit_ae coordinates).mono ?_
    intro points unit
    refine (rawPointwise points unit).trans ?_
    have count := centralOrdinary_late_allCount_actual (N := N) lower upper points unit
    have major := mul_le_mul_of_nonneg_left count multiplierNonnegative
    change multiplier * (∑ p ∈ coordinates, tailDistributionAllCount N p (sieveSample coordinates points) *
      sprintTailTerminalChildMass (tailLastPrimeChildren p)) ≤
      multiplier * (exp (centralOrdinaryLateEffective * length) * sampleMass points) at major
    exact add_le_add (major.trans_eq (by unfold centralOrdinaryLateMain multiplier length; ring)) le_rfl
  exact centralOrdinaryLate_signed_of_pointwise lower upper sampleMass integrable sampleNonnegative averages actualBound

#print axioms centralOrdinaryLate_signed_of_pointwise
#print axioms centralOrdinaryLate_signed_of_testedCount

end

end UnifiedSievePilot
