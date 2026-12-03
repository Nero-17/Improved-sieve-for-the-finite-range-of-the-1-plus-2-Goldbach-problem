import ChenSections.MiddleRevisedCentralFrequencyLowPrime
import ChenSections.MiddleRevisedCentralFrequencyFrozenNumbers
import ChenSections.MiddleRevisedCentralFrequencyLowPrice

namespace ChenSections.MiddleRevised

open Real MeasureTheory Section4Spectrum

noncomputable section

local instance {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩

private theorem lowPrimeValue_norm_le_frozen [GeneralizedRiemannHypothesis]
    {q N excluded : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (conductor : 1 < χ.conductor) (NPositive : 0 < N) (excludedPositive : 0 < excluded)
    {anchor shortCharge longCharge offset slope mass charge : ℝ} (anchorLower : 90 ≤ anchor)
    (ordered : anchor ≤ log (N : ℝ))
    (modulusUpper : log ((q * excluded : ℕ) : ℝ) ≤ 2 * log (N : ℝ) + log 105)
    (conductorUpper : log (χ.conductor : ℝ) ≤ commonFrequencyLowLogCeiling (log (N : ℝ)))
    (shortFrozen : commonFrequencyFrozenShortCharge anchor anchorLower ≤ shortCharge)
    (longFrozen : commonFrequencyFrozenLongCharge anchor anchorLower ≤ longCharge)
    (slopeUpper : commonFrequencyFrozenLongSlope anchor ≤ slope) (offsetUpper : longCharge + slope * 7.322 ≤ offset)
    (shortNonnegative : 0 ≤ shortCharge) (longNonnegative : 0 ≤ longCharge) (offsetNonnegative : 0 ≤ offset)
    (massNonnegative : 0 ≤ mass) (chargeNonnegative : 0 ≤ charge)
    (anchorRate : 2 * slope ≤ (9 / (2 * anchor)) *
      (offset + slope * (commonFrequencyLowLogCeiling anchor + 1.5518)))
    (shortMoments : let E := longWindowTransformEnvelope (centralMWindow anchor anchorLower)
      Integrable E ∧ Integrable (fun x => E x * (0.2 + log (4 + |x|))) ∧
        poissonEnvelopeMass E ≤ mass ∧ poissonEnvelopeCharge E 0 shortCharge ≤ charge) :
    ‖commonFrequencyLowPrimeValue (anchorLower.trans ordered) excluded χ‖ ≤
      sqrt (N : ℝ) * commonFrequencyLowWindowPrice anchor offset slope mass charge (log (N : ℝ)) := by
  let length := log (N : ℝ)
  let hLength := anchorLower.trans ordered
  let ell := commonFrequencyLowLogCeiling length
  let t := 9 / (2 * anchor)
  let E := longWindowTransformEnvelope (centralMWindow anchor anchorLower)
  let short (height : ℝ) := ‖commonFrequencyPrunedPrimeColumn (commonFrequencyShortWindow hLength) χ N excluded height‖
  let long (height : ℝ) := ‖commonFrequencyPrunedPrimeColumn (commonFrequencyLongWindow hLength) χ N 1 height‖
  let atCut := offset + slope * (ell + log 4.72)
  obtain ⟨envelopeIntegrable, chargeIntegrable, massUpper, chargeUpper⟩ := shortMoments
  have tNonnegative : 0 ≤ t := div_nonneg (by norm_num) (by linarith)
  have tSmall : t < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have denominatorPositive : 0 < 1 - t := sub_pos.mpr tSmall
  have ellNonnegative : 0 ≤ ell := by unfold ell commonFrequencyLowLogCeiling length; linarith
  have ellMonotone : commonFrequencyLowLogCeiling anchor ≤ ell := by
    unfold ell commonFrequencyLowLogCeiling length
    linarith
  have slopeNonnegative := (commonFrequency_frozenLongSlope_nonneg anchorLower).trans slopeUpper
  have logConstantNonnegative : 0 ≤ log (4.72 : ℝ) := log_nonneg (by norm_num)
  have atCutNonnegative : 0 ≤ atCut := by unfold atCut; positivity
  have atCutLower : offset + slope * (commonFrequencyLowLogCeiling anchor + 1.5518) ≤ atCut :=
    add_le_add_right (mul_le_mul_of_nonneg_left (add_le_add ellMonotone commonFrequency_log_four_point_seven_two.1)
      slopeNonnegative) offset
  have slopeBound : 2 * slope ≤ t * atCut := anchorRate.trans (mul_le_mul_of_nonneg_left atCutLower tNonnegative)
  have longModulusUpper : log ((q * 1 : ℕ) : ℝ) ≤ 2 * length + log 105 := by
    refine (log_le_log (by exact_mod_cast Nat.mul_pos (NeZero.pos q) Nat.one_pos) ?_).trans modulusUpper
    exact_mod_cast Nat.mul_le_mul_left q (Nat.succ_le_of_lt excludedPositive)
  have shortBound (y : ℝ) : ENNReal.ofReal (short y) ≤ ENNReal.ofReal shortCharge +
      dirichletZeroEnvelope conductor χ.primitiveCharacter_isPrimitive E y :=
    commonFrequency_short_columnEnvelope_le χ conductor NPositive excludedPositive anchorLower ordered
      modulusUpper shortFrozen y
  have longBound (y : ℝ) : long y ≤ offset + slope * (ell + log (4 + |y|)) := by
    have physical := commonFrequency_long_column_le χ conductor NPositive Nat.one_pos anchorLower ordered
      longModulusUpper longNonnegative longFrozen y
    have logNonnegative : 0 ≤ log (χ.conductor : ℝ) := log_nonneg (by exact_mod_cast conductor.le)
    have heightNonnegative : 0 ≤ log (4 + |y|) := log_nonneg (by linarith [abs_nonneg y])
    have slopeActual := commonFrequency_frozenLongSlope_nonneg anchorLower
    calc
      _ ≤ (longCharge + commonFrequencyFrozenLongSlope anchor * 7.322) +
          commonFrequencyFrozenLongSlope anchor * (log (χ.conductor : ℝ) + log (4 + |y|)) := physical
      _ ≤ (longCharge + slope * 7.322) + slope * (ell + log (4 + |y|)) :=
        add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right slopeUpper (by norm_num)))
          (mul_le_mul slopeUpper (add_le_add conductorUpper le_rfl) (add_nonneg logNonnegative heightNonnegative)
            slopeNonnegative)
      _ ≤ _ := add_le_add offsetUpper le_rfl
  have chargeFormula := poissonEnvelopeCharge_with_conductor envelopeIntegrable chargeIntegrable ell shortCharge
  have totalCharge : poissonEnvelopeCharge E ell shortCharge ≤ charge + mass * ell := by
    rw [chargeFormula.2]
    exact add_le_add chargeUpper (mul_le_mul_of_nonneg_right massUpper ellNonnegative)
  have shortMeasurable := (commonFrequency_prunedPrimeColumn_continuous
    (commonFrequencyShortWindow hLength) χ N excluded).norm.measurable
  have longMeasurable := (commonFrequency_prunedPrimeColumn_continuous
    (commonFrequencyLongWindow hLength) χ N 1).norm.measurable
  have integrated := commonFrequency_lowMellin_integral_le χ.primitiveCharacter conductor
    χ.primitiveCharacter_isPrimitive hLength tNonnegative tSmall slopeNonnegative atCutNonnegative slopeBound
    (longWindowTransformEnvelope_measurable _) (longWindowTransformEnvelope_nonneg _)
    envelopeIntegrable chargeFormula.1 conductorUpper shortNonnegative totalCharge shortMeasurable longMeasurable
    (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) shortBound longBound
  have positiveMass : 0 ≤ poissonEnvelopeMass E := by
    unfold poissonEnvelopeMass
    exact div_nonneg (integral_nonneg (longWindowTransformEnvelope_nonneg _)) (by positivity)
  have cutoffCompare : atCut ≤ offset + slope * (ell + 1.552) :=
    add_le_add_right (mul_le_mul_of_nonneg_left (add_le_add_right commonFrequency_log_four_point_seven_two.2 ell)
      slopeNonnegative) offset
  have chargeCompare : (charge + mass * ell) / (1 - t) + t * poissonEnvelopeMass E / (1 - t) ^ 2 ≤
      (charge + mass * ell) / (1 - t) + t * mass / (1 - t) ^ 2 := by
    exact add_le_add le_rfl (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left massUpper tNonnegative) (sq_nonneg _))
  have denominatorTermNonnegative : 0 ≤ (charge + mass * ell) / (1 - t) + t * poissonEnvelopeMass E / (1 - t) ^ 2 :=
    by positivity
  have densityNonnegative : 0 ≤ (1 + 4 / sqrt (3 : ℝ)) / 13 := by positivity
  refine (commonFrequency_low_prime_norm_le_integral hLength NPositive excluded χ).trans ?_
  apply mul_le_mul_of_nonneg_left _ (sqrt_nonneg _)
  refine integrated.2.trans ?_
  have leadingBound : ((1 + 4 / sqrt 3) / 13) * atCut ^ 2 / 4 ≤
      (0.25457 / 4) * (offset + slope * (ell + 1.552)) ^ 2 := by
    calc
      _ ≤ 0.25457 * (offset + slope * (ell + 1.552)) ^ 2 / 4 := div_le_div_of_nonneg_right
        (mul_le_mul commonFrequency_mellinKernel_mass_lt.le (pow_le_pow_left₀ atCutNonnegative cutoffCompare 2)
          (sq_nonneg _) (by norm_num)) (by norm_num)
      _ = _ := by ring
  exact mul_le_mul leadingBound chargeCompare denominatorTermNonnegative (by positivity)

theorem commonFrequency_lowPrimeValue_ninety_le [GeneralizedRiemannHypothesis]
    {q N excluded : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (conductor : 1 < χ.conductor)
    (NPositive : 0 < N) (excludedPositive : 0 < excluded) (lengthLower : 90 ≤ log (N : ℝ))
    (modulusUpper : log ((q * excluded : ℕ) : ℝ) ≤ 2 * log (N : ℝ) + log 105)
    (conductorUpper : log (χ.conductor : ℝ) ≤ commonFrequencyLowLogCeiling (log (N : ℝ))) :
    ‖commonFrequencyLowPrimeValue lengthLower excluded χ‖ ≤
      sqrt (N : ℝ) * commonFrequencyLowWindowPrice 90 1.84523 0.209 0.61304 4.212 (log (N : ℝ)) :=
  lowPrimeValue_norm_le_frozen χ conductor NPositive excludedPositive le_rfl lengthLower modulusUpper conductorUpper
    commonFrequency_frozenShortNumbers_ninety.1 commonFrequency_frozenLongNumbers_ninety.1
    commonFrequency_frozenLongNumbers_ninety.2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num [commonFrequencyLowLogCeiling]) commonFrequency_frozenShortNumbers_ninety.2

theorem commonFrequency_lowPrimeValue_oneHundredFive_le [GeneralizedRiemannHypothesis]
    {q N excluded : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (conductor : 1 < χ.conductor)
    (NPositive : 0 < N) (excludedPositive : 0 < excluded) (lengthLower : 105 ≤ log (N : ℝ))
    (modulusUpper : log ((q * excluded : ℕ) : ℝ) ≤ 2 * log (N : ℝ) + log 105)
    (conductorUpper : log (χ.conductor : ℝ) ≤ commonFrequencyLowLogCeiling (log (N : ℝ))) :
    ‖commonFrequencyLowPrimeValue ((by norm_num : (90 : ℝ) ≤ 105).trans lengthLower) excluded χ‖ ≤
      sqrt (N : ℝ) * commonFrequencyLowWindowPrice 105 1.83139 0.20756 0.53530 3.592 (log (N : ℝ)) :=
  lowPrimeValue_norm_le_frozen χ conductor NPositive excludedPositive (by norm_num : (90 : ℝ) ≤ 105)
    lengthLower modulusUpper conductorUpper commonFrequency_frozenShortNumbers_oneHundredFive.1
    commonFrequency_frozenLongNumbers_oneHundredFive.1 commonFrequency_frozenLongNumbers_oneHundredFive.2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [commonFrequencyLowLogCeiling]) commonFrequency_frozenShortNumbers_oneHundredFive.2

#print axioms commonFrequency_lowPrimeValue_ninety_le
#print axioms commonFrequency_lowPrimeValue_oneHundredFive_le

end

end ChenSections.MiddleRevised
