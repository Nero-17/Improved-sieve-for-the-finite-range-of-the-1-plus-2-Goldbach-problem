import SprintCentralSieveSwitchNormalization
import SprintCentralSieveSwitchReserve
import SprintCentralSieveMonotonicity

namespace UnifiedSievePilot

open Finset Real Set
open scoped Classical

noncomputable section

/-- From the true Selberg core to the physical switched sum on any middle
or upper row, charging the missing primes to the normalized half-mark refund. -/
theorem central_switched_physical_budget {N : ℕ} {charge : ℝ}
    (lower : 90 ≤ log (N : ℝ)) (chargeNonnegative : 0 ≤ charge) (chargeAtMost : charge ≤ 2 / 5)
    (coreBound :
      switchedCoreScore N ⌊switchedRadius (log (N : ℝ))⌋₊ ≤
        charge * (((N : ℝ) / 6) * ordinaryHeadVolume N * switchedAllActiveTailVolume N)) :
    actualSwitchedScore N ≤ (charge + 1 / (10 : ℝ) ^ 18) * sieveScale N + sampleOmittedRefund N := by
  let length := log (N : ℝ)
  let radius := switchedRadius length
  let virtual := switchedVirtualSurvivalProduct (switchedMissingPrimes N ⌊radius⌋₊).toList
  let omitted := switchedOmittedSurvival N radius
  let allActive := ((N : ℝ) / 6) * ordinaryHeadVolume N * switchedAllActiveTailVolume N
  have lengthPositive : 0 < length := by dsimp [length]; linarith only [lower]
  have numberPositive : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num [length] at lengthPositive)
  have cutoffLower := central_cutoff_gt_seventySeven lower
  have cutoffLeRadius := central_cutoff_le_switchedRadius ((by norm_num : (42.83 : ℝ) ≤ 90).trans lower)
  have headBelow : (7 : ℝ) ≤ exp ((3 / 32) * length) := by linarith only [cutoffLower]
  have virtualPositive : 0 < virtual := by
    apply switchedVirtualSurvivalProduct_pos
    intro p member
    have eligible := (mem_filter.mp (Finset.mem_toList.mp member)).1
    exact (by decide : 2 < 11).trans_le (switchedEligiblePrimes_spec eligible).1
  have missing := central_switched_omitted_normalization (radius := radius) lengthPositive cutoffLower
    chargeNonnegative chargeAtMost
  have normalize : sieveScale N * virtual = allActive * omitted :=
    central_switched_normalization_split numberPositive headBelow cutoffLeRadius
  have splitCost : switchedAmbientScore N ⌊radius⌋₊ ≤ (charge / omitted) * sieveScale N := by
    apply le_of_mul_le_mul_right _ virtualPositive
    calc
      _ ≤ charge * allActive := coreBound
      _ = (charge / omitted) * (allActive * omitted) := by
        have nonzero : omitted ≠ 0 := missing.1.ne'
        field_simp [nonzero]
        <;> ring
      _ = _ :=
        (congrArg (fun volume => (charge / omitted) * volume) normalize.symm).trans
          (mul_assoc (charge / omitted) (sieveScale N) virtual).symm
  have cutoff : (3 : ℝ) < exp ((3 / 32) * length) := by linarith only [headBelow]
  have radiusFloor : 7 ≤ ⌊radius⌋₊ :=
    (Nat.le_floor_iff (switchedRadius_pos length).le).mpr (headBelow.trans cutoffLeRadius)
  let smallComplement :=
    ∑ p ∈ (siftedPrimeInputs N).filter (fun p => p ≤ ⌊radius⌋₊), quadraticPrimeWeight N p *
      revisedUpperTripleCharge length (N - p)
  let largeComplement :=
    ∑ p ∈ (siftedPrimeInputs N).filter (fun p => ¬p ≤ ⌊radius⌋₊), quadraticPrimeWeight N p *
      switchedPhysicalTripleCharge N ⌊radius⌋₊ p
  have physical : actualSwitchedScore N ≤ smallComplement + largeComplement :=
    actualSwitchedScore_le_physical_budget lengthPositive cutoff radiusFloor
  have small : smallComplement ≤ sieveScale N / (10 : ℝ) ^ 18 :=
    central_switched_small_complement lower
  have ambient : largeComplement ≤ switchedAmbientScore N ⌊radius⌋₊ :=
    switchedPhysicalSum_le_ambient (radius := ⌊radius⌋₊) numberPositive
  have chargeBound : switchedAmbientScore N ⌊radius⌋₊ ≤
      (charge + switchedOmittedHalfMark N radius) * sieveScale N :=
    splitCost.trans (mul_le_mul_of_nonneg_right missing.2 (sieveScale_pos numberPositive).le)
  calc
    _ ≤ sieveScale N / (10 : ℝ) ^ 18 +
        (charge + switchedOmittedHalfMark N radius) * sieveScale N :=
      physical.trans (add_le_add small (ambient.trans chargeBound))
    _ = _ := by unfold sampleOmittedRefund; dsimp only [radius, length]; ring

/-- The spare middle-range numerical margin pays the explicit small-complement
reserve when applying the actual switched comparison. -/
theorem central_actual_margin_of_small_reserve {N : ℕ} {continuousPrincipal : ℝ → ℝ}
    {omittedPrimeAllowance : ℝ}
    (lower : 90 ≤ log (N : ℝ)) (upper : log (N : ℝ) ≤ 285)
    (principalMonotone : MonotoneOn continuousPrincipal (Icc (25.2 / 285 : ℝ) (25.2 / 90)))
    (endpoints : CentralPrincipalEndpoints continuousPrincipal)
    (ordinary :
      (continuousPrincipal (25.2 / log (N : ℝ)) - 0.207559680 - centralDistributionPrice (log (N : ℝ))) *
        sieveScale N + omittedPrimeAllowance ≤ actualOrdinaryScore N)
    (switched : actualSwitchedScore N ≤
      (centralSwitchedPrice (log (N : ℝ)) + 1 / (10 : ℝ) ^ 18) * sieveScale N + omittedPrimeAllowance) :
    (3 / 10000 : ℝ) * sieveScale N < actualOrdinaryScore N - actualSwitchedScore N ∧
      HasRepresentation N := by
  have lengthPositive : 0 < log (N : ℝ) := by linarith only [lower]
  have numberPositive : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at lengthPositive)
  have scalePositive := sieveScale_pos numberPositive
  have margin := central_continuous_margin_of_endpoints principalMonotone central_required_price_antitoneOn
    endpoints lower upper
  have strict := mul_lt_mul_of_pos_right
    ((show (3 / 10000 : ℝ) + 1 / (10 : ℝ) ^ 18 < 0.000317 by norm_num).trans_le margin)
    scalePositive
  simp only [centralRequiredPrice, sub_mul, add_mul] at strict ordinary switched
  have actualMargin : (3 / 10000 : ℝ) * sieveScale N < actualOrdinaryScore N - actualSwitchedScore N := by
    linarith only [strict, ordinary, switched]
  have positiveMargin := mul_pos (by norm_num : (0 : ℝ) < 3 / 10000) scalePositive
  exact ⟨actualMargin, representation_of_actual_scores lengthPositive (sub_pos.mp (positiveMargin.trans actualMargin))⟩

theorem central_switched_price_bounds {length : ℝ} (lower : 90 ≤ length) :
    0 ≤ centralSwitchedPrice length ∧ centralSwitchedPrice length ≤ 2 / 5 := by
  have shiftNonnegative : 0 ≤ length - 90 := sub_nonneg.mpr lower
  have lengthPositive : 0 < length := by linarith only [lower]
  have radialNumerator : 0 < 0.27629 * length - 1.345 := by linarith only [lower]
  have radialDenominator : 0 < 0.2375 * length - 1.465 := by linarith only [lower]
  refine ⟨?_, ?_⟩
  · unfold centralSwitchedPrice centralCubicTaylor
    positivity
  have distributionNonnegative : 0 ≤ centralDistributionPrice length := by
    have ratioDenominator : 0 < length - 66 := by linarith only [lower]
    have ratio : (-3 / 4 : ℝ) ≤ (length - 108) / (length - 66) :=
      (le_div_iff₀ ratioDenominator).mpr (by linarith only [lower])
    have denominator :
        length + 0.0007 * (length - 90) * (length - 108) =
          90 + 0.9874 * (length - 90) + 0.0007 * (length - 90) ^ 2 := by ring
    unfold centralDistributionPrice
    rw [denominator, mul_div_assoc]
    exact div_nonneg (by linarith only [ratio]) (by positivity)
  have required := central_required_price_antitone
    (show (90 : ℝ) ∈ Ici (90 : ℝ) by simp) (show length ∈ Ici (90 : ℝ) from lower) lower
  have initial : centralRequiredPrice 90 ≤ 0.423093 := by
    norm_num [centralRequiredPrice, centralDistributionPrice, centralSwitchedPrice, centralCubicTaylor]
  unfold centralRequiredPrice at required
  unfold centralRequiredPrice at initial
  linarith only [required, initial, distributionNonnegative]

/-- Middle comparison from a bound on the true Selberg square before
missing-prime normalization, using the same refund on the ordinary sum. -/
theorem central_actual_margin_of_selberg {N : ℕ} {continuousPrincipal : ℝ → ℝ}
    (lower : 90 ≤ log (N : ℝ)) (upper : log (N : ℝ) ≤ 285)
    (principalMonotone : MonotoneOn continuousPrincipal (Icc (25.2 / 285 : ℝ) (25.2 / 90)))
    (endpoints : CentralPrincipalEndpoints continuousPrincipal)
    (ordinary :
      (continuousPrincipal (25.2 / log (N : ℝ)) - 0.207559680 - centralDistributionPrice (log (N : ℝ))) *
        sieveScale N + sampleOmittedRefund N ≤ actualOrdinaryScore N)
    (switched :
      switchedCoreScore N ⌊switchedRadius (log (N : ℝ))⌋₊ ≤
        centralSwitchedPrice (log (N : ℝ)) *
          (((N : ℝ) / 6) * ordinaryHeadVolume N * switchedAllActiveTailVolume N)) :
    (3 / 10000 : ℝ) * sieveScale N < actualOrdinaryScore N - actualSwitchedScore N ∧
      HasRepresentation N := by
  obtain ⟨priceNonnegative, priceAtMost⟩ := central_switched_price_bounds lower
  exact central_actual_margin_of_small_reserve lower upper principalMonotone endpoints ordinary
    (central_switched_physical_budget lower priceNonnegative priceAtMost switched)

#print axioms central_switched_physical_budget
#print axioms central_actual_margin_of_small_reserve
#print axioms central_actual_margin_of_selberg

end

end UnifiedSievePilot
