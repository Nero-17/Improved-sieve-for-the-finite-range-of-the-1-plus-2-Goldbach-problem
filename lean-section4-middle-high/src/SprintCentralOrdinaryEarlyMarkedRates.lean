import SprintCentralOrdinaryEarlyMarkedSupport
import SprintCentralOrdinaryEarlyRateTransport

namespace UnifiedSievePilot

open Real ChenSections Finset

noncomputable section

def centralEarlyThresholdAt (length : ℝ) (last : ℕ) : ℝ :=
  max ((centralEarlyTestedSlope : ℝ) * length - (centralLastPrimeMaxCharge last : ℝ) -
    2 * ((3 / 32 : ℝ) * length) - 4) ((3 / 32 : ℝ) * length)

theorem centralEarlyThresholdAt_scale {length : ℝ} (large : 90 ≤ length) (last : ℕ)
    (chargeNonnegative : 0 ≤ centralLastPrimeMaxCharge last) :
    length / 90 * (centralEarlyFrozenThreshold last : ℝ) ≤ centralEarlyThresholdAt length last := by
  unfold centralEarlyFrozenThreshold centralEarlyFrozenCutoff centralEarlyThresholdAt
  push_cast
  apply centralEarly_max_window_scale
  · have nonnegative : 0 ≤ (centralLastPrimeMaxCharge last : ℝ) + 4 :=
      add_nonneg (by exact_mod_cast chargeNonnegative) (by norm_num)
    convert centralEarly_linear_window_scale large (slope := (centralEarlyTestedSlope : ℝ) - 2 * (3 / 32))
        nonnegative using 1 <;> ring
  · apply le_of_eq
    ring

private theorem centralEarlyFrozenThreshold_pos (last : ℕ) : 0 < (centralEarlyFrozenThreshold last : ℝ) := by
  unfold centralEarlyFrozenThreshold centralEarlyFrozenCutoff
  push_cast
  exact (by norm_num : (0 : ℝ) < (3 / 32) * 90).trans_le (le_max_right _ _)

/-- The three frozen rate comparisons for the actual retained marked column.
The last-coordinate proxy is bounded above by its frozen charge and below by
the corresponding true label in the Rosser test. -/
theorem centralEarly_markedColumn_frozenRates [GeneralizedRiemannHypothesis]
    {N larger smaller last largerRight smallerRight : ℕ} {sample : ℕ → ℝ}
    {cutoff lastCharge : ℝ} (lengthLarge : 90 ≤ log (N : ℝ))
    (cutoffLarge : 4500 ≤ cutoff)
    (thresholdBelow : centralEarlyThresholdAt (log (N : ℝ)) last ≤ log cutoff)
    (chargeNonnegative : 0 ≤ centralLastPrimeMaxCharge last)
    (chargeBounded : lastCharge ≤ (centralLastPrimeMaxCharge last : ℝ))
    (largerPositive : 0 < larger) (smallerPositive : 0 < smaller)
    (largerBelow : larger ≤ largerRight) (smallerBelow : smaller ≤ smallerRight)
    (largerLabel : 0.9963 * log (larger : ℝ) ≤ ordinaryPhysicalLabel (log (N : ℝ)) sample larger)
    (smallerLabel : 0.9963 * log (smaller : ℝ) ≤ ordinaryPhysicalLabel (log (N : ℝ)) sample smaller)
    (lastChargeBelow : lastCharge ≤ 3 * ordinaryPhysicalLabel (log (N : ℝ)) sample last / 0.9963) :
    let length := log (N : ℝ)
    let raw := ((centralEarlyMarkedColumn N larger smaller last sample cutoff).card : ℝ) *
      exp (-((centralEarlyTestedSlope : ℝ) * length - lastCharge))
    raw ≤ (90 / length) * centralEarlyFrozenBoxRate last ∧
    raw ≤ (90 / length) * centralEarlyFrozenCubeRate last largerRight * ((larger : ℝ)⁻¹)^3 ∧
    raw ≤ (90 / length) * centralEarlyFrozenHarmonicRate last smallerRight largerRight *
      ((smaller : ℝ)⁻¹ * (larger : ℝ)⁻¹) := by
  intro length raw
  let slope : ℝ := (centralEarlyTestedSlope : ℝ)
  let threshold := centralEarlyThresholdAt length last
  let oldThreshold : ℝ := centralEarlyFrozenThreshold last
  let marks := centralEarlyMarkedColumn N larger smaller last sample cutoff
  have heightPositive : 0 < length := by linarith only [lengthLarge]
  have thresholdScale : length / 90 * oldThreshold ≤ threshold :=
    centralEarlyThresholdAt_scale lengthLarge last chargeNonnegative
  have thresholdPositive : 0 < threshold :=
    (mul_pos (by positivity) (centralEarlyFrozenThreshold_pos last)).trans_le thresholdScale
  have one : 0 < (larger : ℝ) := by exact_mod_cast largerPositive
  have two : 0 < (smaller : ℝ) := by exact_mod_cast smallerPositive
  have largerLog := log_le_log one (show (larger : ℝ) ≤ largerRight by exact_mod_cast largerBelow)
  have smallerLog := log_le_log two (show (smaller : ℝ) ≤ smallerRight by exact_mod_cast smallerBelow)
  have windows (mark : ℕ) (member : mark ∈ marks) :=
    centralEarly_markedColumn_support largerPositive smallerPositive largerLabel smallerLabel lastChargeBelow member
  have boxCoordinatePositive : (0 : ℝ) < 21 / 80 * 90 := by norm_num
  have boxCoordinate : (21 / 80 : ℝ) * length ≤ log (exp ((21 / 80) * length)) := by rw [log_exp]
  have boxRaw := centralEarly_prime_column_le cutoffLarge (exp_pos _) thresholdPositive thresholdBelow
    boxCoordinate (fun mark member => ⟨(windows mark member).1, (windows mark member).2.1,
      (windows mark member).2.2.1⟩)
  have boxWindowScale :
      length / 90 * ((21 / 80 : ℝ) * 90) ≤ max threshold ((21 / 80) * length) := by
    have identity : length / 90 * ((21 / 80 : ℝ) * 90) = (21 / 80 : ℝ) * length := by ring
    rw [identity]
    exact le_max_right _ _
  have boxPrice := centralEarly_prime_price_min_scale lengthLarge boxCoordinatePositive
    (centralEarlyFrozenThreshold_pos last) boxWindowScale thresholdScale
  have chargeExp : exp lastCharge ≤ exp (centralLastPrimeMaxCharge last : ℝ) :=
    exp_le_exp.mpr chargeBounded
  have splitExp : exp (-((slope - (21 / 80 : ℝ)) * length)) ≤ exp (-3 * (centralEarlyFrozenSplit : ℝ)) := by
    apply exp_le_exp.mpr
    unfold centralEarlyFrozenSplit slope
    push_cast
    norm_num [centralEarlyTestedSlope]
    linarith only [lengthLarge]
  have boxScaled := mul_le_mul_of_nonneg_right boxRaw (exp_pos (-(slope * length - lastCharge))).le
  have normBox : exp ((21 / 80 : ℝ) * length) * exp (-(slope * length - lastCharge)) =
      exp lastCharge * exp (-(slope - 21 / 80) * length) := by
    rw [← exp_add, ← exp_add]
    congr 1
    ring
  have boxDensityNN : 0 ≤ min (1 / threshold)
      (centralEarlyPrimeDensityPrice (max threshold ((21 / 80 : ℝ) * length))) := by
    refine le_min (by positivity) ?_
    unfold centralEarlyPrimeDensityPrice
    have capPositive : 0 < max threshold ((21 / 80 : ℝ) * length) :=
      thresholdPositive.trans_le (le_max_left _ _)
    positivity
  constructor
  · unfold centralEarlyFrozenBoxRate
    calc
      raw ≤ _ := boxScaled
      _ = (exp lastCharge * exp (-(slope - 21 / 80) * length)) *
          min (1 / threshold) (centralEarlyPrimeDensityPrice (max threshold ((21 / 80 : ℝ) * length))) := by
        linear_combination (min (1 / threshold)
          (centralEarlyPrimeDensityPrice (max threshold ((21 / 80 : ℝ) * length)))) * normBox
      _ ≤ _ := by
        have e := mul_le_mul chargeExp splitExp (exp_pos _).le (exp_pos _).le
        have result := mul_le_mul e boxPrice boxDensityNN (by positivity :
          0 ≤ exp (centralLastPrimeMaxCharge last : ℝ) * exp (-3 * (centralEarlyFrozenSplit : ℝ)))
        convert result using 1 <;> ring
  let cubeWindow := slope * length - 3 * log (largerRight : ℝ)
  let cubeEndpoint := exp (slope * length) / (larger : ℝ)^3
  have cubeCoordinate : cubeWindow ≤ log cubeEndpoint := by
    unfold cubeWindow cubeEndpoint
    rw [log_div (exp_pos _).ne' (pow_pos one 3).ne', log_exp, log_pow]
    norm_num only [Nat.cast_ofNat]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left largerLog (by norm_num)) _
  have cubeRaw := centralEarly_prime_column_le cutoffLarge (by unfold cubeEndpoint; positivity)
    thresholdPositive thresholdBelow cubeCoordinate
    (fun mark member => ⟨(windows mark member).1, (windows mark member).2.1, (windows mark member).2.2.2.1⟩)
  have cubeWindowScale :
      length / 90 * (max oldThreshold (((centralEarlyTestedSlope * 90 : ℚ) : ℝ) - 3 * log (largerRight : ℝ))) ≤
        max threshold cubeWindow := by
    apply centralEarly_max_window_scale thresholdScale
    push_cast
    unfold cubeWindow slope
    exact centralEarly_linear_window_scale lengthLarge (mul_nonneg (by norm_num) (log_natCast_nonneg _))
  have cubePrice := centralEarly_prime_price_min_scale lengthLarge
    ((centralEarlyFrozenThreshold_pos last).trans_le (le_max_left _ _))
    (centralEarlyFrozenThreshold_pos last) cubeWindowScale thresholdScale
  have cubeComparison :
      min (1 / threshold) (centralEarlyPrimeDensityPrice (max threshold cubeWindow)) ≤
        (90 / length) * min (1 / oldThreshold)
          (centralEarlyPrimeDensityPrice (max oldThreshold
            (((centralEarlyTestedSlope * 90 : ℚ) : ℝ) - 3 * log (largerRight : ℝ)))) := by
    exact cubePrice
  have normCube : cubeEndpoint * exp (-(slope * length - lastCharge)) =
      exp lastCharge * ((larger : ℝ)⁻¹)^3 := by
    unfold cubeEndpoint
    rw [div_mul_eq_mul_div, ← exp_add, show slope * length + -(slope * length - lastCharge) = lastCharge by ring,
      div_eq_mul_inv, inv_pow]
  constructor
  · have paid := mul_le_mul_of_nonneg_right cubeRaw (exp_pos (-(slope * length - lastCharge))).le
    have densityNN : 0 ≤ min (1 / threshold)
        (centralEarlyPrimeDensityPrice (max threshold cubeWindow)) := by
      refine le_min (by positivity) ?_
      unfold centralEarlyPrimeDensityPrice
      have ready : 0 < max threshold cubeWindow := thresholdPositive.trans_le (le_max_left _ _)
      positivity
    have paidDensity := mul_le_mul chargeExp cubeComparison densityNN (exp_pos _).le
    have result := mul_le_mul_of_nonneg_right paidDensity (show 0 ≤ ((larger : ℝ)⁻¹)^3 by positivity)
    unfold centralEarlyFrozenCubeRate raw
    calc
      _ ≤ _ := paid
      _ = exp lastCharge *
          min (1 / threshold) (centralEarlyPrimeDensityPrice (max threshold cubeWindow)) * ((larger : ℝ)⁻¹)^3 := by
        linear_combination (min (1 / threshold)
          (centralEarlyPrimeDensityPrice (max threshold cubeWindow))) * normCube
      _ ≤ _ := by convert result using 1 <;> ring
  let harmonicWindow := slope * length - (centralLastPrimeMaxCharge last : ℝ) -
    log (smallerRight : ℝ) - log (largerRight : ℝ)
  let harmonicEndpoint := exp (slope * length - lastCharge) / ((larger : ℝ) * (smaller : ℝ))
  have harmonicCoordinate : harmonicWindow ≤ log harmonicEndpoint := by
    unfold harmonicWindow harmonicEndpoint
    rw [log_div (exp_pos _).ne' (mul_pos one two).ne', log_exp, log_mul one.ne' two.ne']
    linarith only [chargeBounded, largerLog, smallerLog]
  have harmonicRaw := centralEarly_prime_column_le cutoffLarge (by unfold harmonicEndpoint; positivity)
    thresholdPositive thresholdBelow harmonicCoordinate
    (fun mark member => ⟨(windows mark member).1, (windows mark member).2.1, (windows mark member).2.2.2.2⟩)
  have harmonicWindowScale :
      length / 90 * (max oldThreshold
        (((centralEarlyTestedSlope * 90 - centralLastPrimeMaxCharge last : ℚ) : ℝ) -
          log (smallerRight : ℝ) - log (largerRight : ℝ))) ≤ max threshold harmonicWindow := by
    apply centralEarly_max_window_scale thresholdScale
    push_cast
    unfold harmonicWindow slope
    have charge : 0 ≤ (centralLastPrimeMaxCharge last : ℝ) := by exact_mod_cast chargeNonnegative
    have offset := add_nonneg (add_nonneg charge (log_natCast_nonneg smallerRight)) (log_natCast_nonneg largerRight)
    convert centralEarly_linear_window_scale lengthLarge (slope := (centralEarlyTestedSlope : ℝ)) offset using 1 <;> ring
  have harmonicPrice := centralEarly_prime_price_min_scale lengthLarge
    ((centralEarlyFrozenThreshold_pos last).trans_le (le_max_left _ _))
    (centralEarlyFrozenThreshold_pos last) harmonicWindowScale thresholdScale
  have harmonicComparison :
      min (1 / threshold) (centralEarlyPrimeDensityPrice (max threshold harmonicWindow)) ≤
        (90 / length) * centralEarlyFrozenHarmonicRate last smallerRight largerRight := by
    exact harmonicPrice
  have normHarmonic : harmonicEndpoint * exp (-(slope * length - lastCharge)) =
      (smaller : ℝ)⁻¹ * (larger : ℝ)⁻¹ := by
    unfold harmonicEndpoint
    rw [div_mul_eq_mul_div, ← exp_add, add_neg_cancel, exp_zero, one_div, mul_inv_rev]
  have paid := mul_le_mul_of_nonneg_right harmonicRaw (exp_pos (-(slope * length - lastCharge))).le
  unfold raw
  calc
    _ ≤ _ := paid
    _ = min (1 / threshold) (centralEarlyPrimeDensityPrice (max threshold harmonicWindow)) *
        ((smaller : ℝ)⁻¹ * (larger : ℝ)⁻¹) := by
      linear_combination (min (1 / threshold)
        (centralEarlyPrimeDensityPrice (max threshold harmonicWindow))) * normHarmonic
    _ ≤ _ := mul_le_mul_of_nonneg_right harmonicComparison (by positivity)

#print axioms centralEarly_markedColumn_frozenRates

end
end UnifiedSievePilot
