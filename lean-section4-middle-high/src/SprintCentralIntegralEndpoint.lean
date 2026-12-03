import SprintCentralIntegralExterior
import SprintCentralIntegralExact

namespace UnifiedSievePilot.SprintCentralIntegral

open MeasureTheory Set

noncomputable section

private theorem singletonMass_marked_continuous {cutoff : ℝ}
    (topAtLeastOne : (1 : ℝ) ≤ 1 / cutoff) :
    Continuous (fun mark => singletonMass (markedCapacity cutoff mark) (1 / cutoff)) := by
  have clipContinuous : Continuous (fun mark => continuationEnd (markedCapacity cutoff mark) 1 (1 / cutoff)) := by
    unfold continuationEnd markedCapacity
    fun_prop
  have clipPositive (mark : ℝ) : 0 < continuationEnd (markedCapacity cutoff mark) 1 (1 / cutoff) :=
    zero_lt_one.trans_le (left_le_continuationEnd topAtLeastOne)
  exact (continuous_const.div clipContinuous (fun mark => (clipPositive mark).ne')).sub continuous_const

private theorem singletonIntegrand_integrable {cutoff : ℝ} (cutoffPositive : 0 < cutoff)
    (cutoffUpper : cutoff ≤ 7 / 25) :
    IntervalIntegrable (singletonIntegrand cutoff) volume (3 / 32) (21 / 80) := by
  have topAtLeastOne : (1 : ℝ) ≤ 1 / cutoff := (le_div_iff₀ cutoffPositive).mpr (by linarith)
  have singletonContinuous := singletonMass_marked_continuous topAtLeastOne
  have numeratorContinuous : Continuous
      (fun mark => 1 + singletonMass (markedCapacity cutoff mark) (1 / cutoff) / cutoff) := by
    exact continuous_const.add (singletonContinuous.div_const cutoff)
  have ordered : (3 / 32 : ℝ) ≤ 21 / 80 := by norm_num
  apply ContinuousOn.intervalIntegrable
  apply numeratorContinuous.continuousOn.div (by fun_prop)
  intro mark member
  rw [uIcc_of_le ordered] at member
  exact (mul_pos (by norm_num : (0 : ℝ) < 2) ((by norm_num : (0 : ℝ) < 3 / 32).trans_le member.1)).ne'

theorem marked_extra_integrable (mass : FirstRejectionMass) {cutoff left right : ℝ}
    (cutoffPositive : 0 < cutoff) (topAtLeastOne : (1 : ℝ) ≤ 1 / cutoff)
    (leftPositive : 0 < left) (ordered : left ≤ right) :
    IntervalIntegrable (fun mark => extraMass mass (markedCapacity cutoff mark) (1 / cutoff) / mark)
      volume left right := by
  have increasing : Monotone (fun mark => mass.tested (markedCapacity cutoff mark) (1 / cutoff)) := by
    intro first second ordered
    apply mass.tested_capacity _ topAtLeastOne
    unfold markedCapacity
    exact div_le_div_of_nonneg_right (sub_le_sub_left ordered _) (by positivity)
  have away : (0 : ℝ) ∉ uIcc left right := by
    rw [uIcc_of_le ordered]
    exact fun member => (not_le_of_gt leftPositive) member.1
  have reciprocal : ContinuousOn (fun mark : ℝ => mark⁻¹) (uIcc left right) :=
    continuousOn_id.inv₀ (fun _ member => ne_of_mem_of_not_mem member away)
  have difference := (increasing.intervalIntegrable (μ := volume) (a := left) (b := right)).sub
    ((singletonMass_marked_continuous topAtLeastOne).intervalIntegrable left right)
  simpa only [div_eq_mul_inv, extraMass, Pi.sub_apply] using difference.mul_continuousOn reciprocal

/-- The exact directed integration over the exterior marks feeds the manuscript's (J). -/
theorem continuousPrincipal_lower (mass : FirstRejectionMass) {cutoff rootBound extraBound : ℝ}
    (cutoffPositive : 0 < cutoff) (cutoffUpper : cutoff ≤ 7 / 25)
    (extraIntegrable : IntervalIntegrable
      (fun mark => extraMass mass (markedCapacity cutoff mark) (1 / cutoff) / mark)
      volume (3 / 32 : ℝ) (21 / 80 : ℝ))
    (root : mass.untested ((19 / 40) / ((3 / 32) * cutoff)) (1 / cutoff) ≤ rootBound)
    (extra : (1 / 2 : ℝ) *
      (∫ mark in (3 / 32 : ℝ)..(21 / 80 : ℝ), extraMass mass (markedCapacity cutoff mark) (1 / cutoff) / mark) ≤
        extraBound) :
    1 - rootBound / cutoff - 0.53585861388132 - extraBound / cutoff ≤
      continuousPrincipal mass.untested mass.tested cutoff := by
  have scaledExtraIntegrable : IntervalIntegrable
      (fun mark => extraMass mass (markedCapacity cutoff mark) (1 / cutoff) / mark / cutoff)
      volume (3 / 32 : ℝ) (21 / 80 : ℝ) := extraIntegrable.div_const _
  have split :
      (∫ mark in (3 / 32 : ℝ)..(21 / 80 : ℝ),
        (1 + mass.tested ((19 / 40 - mark) / ((3 / 32) * cutoff)) (1 / cutoff) / cutoff) / mark) =
          (∫ mark in (3 / 32 : ℝ)..(21 / 80 : ℝ), 2 * singletonIntegrand cutoff mark) +
          (∫ mark in (3 / 32 : ℝ)..(21 / 80 : ℝ),
            extraMass mass (markedCapacity cutoff mark) (1 / cutoff) / mark / cutoff) := by
    rw [← intervalIntegral.integral_add
      ((singletonIntegrand_integrable cutoffPositive cutoffUpper).const_mul 2) scaledExtraIntegrable]
    apply intervalIntegral.integral_congr
    intro mark _
    unfold singletonIntegrand extraMass markedCapacity
    ring
  unfold continuousPrincipal
  rw [split, intervalIntegral.integral_const_mul,
    singletonIntegral_eq cutoffPositive cutoffUpper, intervalIntegral.integral_div]
  have extraScaled := div_le_div_of_nonneg_right extra cutoffPositive.le
  have rootScaled := div_le_div_of_nonneg_right root cutoffPositive.le
  nlinarith only [extraScaled, rootScaled, exteriorSingleton_le, show
    (1 / 2 : ℝ) * (∫ mark in (3 / 32 : ℝ)..(21 / 80 : ℝ),
      extraMass mass (markedCapacity cutoff mark) (1 / cutoff) / mark) / cutoff =
      (1 / 2 : ℝ) * ((∫ mark in (3 / 32 : ℝ)..(21 / 80 : ℝ),
        extraMass mass (markedCapacity cutoff mark) (1 / cutoff) / mark) / cutoff) by ring]

set_option maxHeartbeats 900000 in
theorem endpoint_rational_comparison (row : Fin 6) :
    (endpointPrincipalLower row : ℝ) / 10 ^ 6 ≤
      1 - ((endpointRootBound row : ℝ) / 10 ^ 12) / (25.2 / endpoint row) -
        0.53585861388132 - ((endpointExteriorBound row : ℝ) / 10 ^ 24) / (25.2 / endpoint row) := by
  fin_cases row <;>
    norm_num [endpoint, endpointRootBound, endpointExteriorBound, endpointPrincipalLower]

/-- The six manuscript endpoint comparisons, once supplied the two directed
certificates for the actual rejection masses. -/
theorem continuousPrincipal_endpoints (mass : FirstRejectionMass) (row : Fin 6)
    (integrable : IntervalIntegrable
      (fun mark => extraMass mass (markedCapacity (25.2 / endpoint row) mark) (1 / (25.2 / endpoint row)) / mark)
      volume (3 / 32 : ℝ) (21 / 80 : ℝ))
    (root : mass.untested ((19 / 40) / ((3 / 32) * (25.2 / endpoint row))) (1 / (25.2 / endpoint row)) ≤
      (endpointRootBound row : ℝ) / 10 ^ 12)
    (extra : (1 / 2 : ℝ) * (∫ mark in (3 / 32 : ℝ)..(21 / 80 : ℝ),
      extraMass mass (markedCapacity (25.2 / endpoint row) mark) (1 / (25.2 / endpoint row)) / mark) ≤
      (endpointExteriorBound row : ℝ) / 10 ^ 24) :
    (endpointPrincipalLower row : ℝ) / 10 ^ 6 ≤
      continuousPrincipal mass.untested mass.tested (25.2 / endpoint row) := by
  have cutoffPositive : (0 : ℝ) < 25.2 / endpoint row := by
    fin_cases row <;> norm_num [endpoint]
  have cutoffUpper : (25.2 : ℝ) / endpoint row ≤ 7 / 25 := by
    fin_cases row <;> norm_num [endpoint]
  exact (endpoint_rational_comparison row).trans
    (continuousPrincipal_lower mass cutoffPositive cutoffUpper integrable root extra)

#print axioms continuousPrincipal_endpoints

end

end UnifiedSievePilot.SprintCentralIntegral
