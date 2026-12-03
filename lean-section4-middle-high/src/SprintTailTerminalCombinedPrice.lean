import SprintTailTerminalNormalization
import SprintTailTerminalSecondary
import SprintTailTerminalScale
import SprintTailTerminalSmallPrimeAnchor
import SprintTailTerminalLargePrimeAnchor
import SprintTailTerminalSingleton
import SprintTailWeightedPhysicalMargin

namespace UnifiedSievePilot

open Real Finset ChenSections

noncomputable section

def sprintTailTerminalEffective : ℝ := (19 / 40) / 0.9986

def sprintTailTerminalMainPrice (N : ℕ) (averagedMass : ℝ) : ℝ :=
  let length := log (N : ℝ)
  let effective := sprintTailTerminalEffective
  (5 / 2) * sqrt (N : ℝ) * (1.06 * ((50 / 193) * effective * length)) * exp (effective * length) *
    (averagedMass * sprintTailTerminalSmallPrimeShape effective length +
      0.000162 * sprintTailTerminalLargePrimeShape length +
      sprintTailTerminalSingletonShape effective length)

def sprintTailTerminalSecondaryPrice (length : ℝ) : ℝ :=
  (exp (0.476 * length) + 1) *
    ((5 / 2) * (2 + (4 / 5) * length^2 + (exp ((3 / 32) * length) + 514) * length / 4) +
      (exp ((3 / 32) * length) + 514) * length / 4)

set_option linter.concreteInstances false in
set_option maxHeartbeats 1300000 in
/-- Normalize the three terminal count contributions and the pooled
secondary term in actual sieve units. -/
theorem sprintTailTerminal_weighted_error_le [GeneralizedRiemannHypothesis] {N : ℕ}
    {averagedMass actual : ℝ} (tail : 280 ≤ log (N : ℝ))
    (massNonnegative : 0 ≤ averagedMass) (massUpper : averagedMass ≤ 0.003104)
    (rawBound : actual ≤ sprintTailTerminalMainPrice N averagedMass +
      sprintTailTerminalSecondaryPrice (log (N : ℝ))) :
    log (N : ℝ) * exp (0.0015 * (log (N : ℝ) - 108)) * actual ≤ 1.183 * sieveScale N := by
  let length := log (N : ℝ)
  let effective := sprintTailTerminalEffective
  let tilt := length * exp (0.0015 * (length - 108))
  let short := sprintTailTerminalSmallPrimeShape effective length
  let long := sprintTailTerminalLargePrimeShape length
  let singleton := sprintTailTerminalSingletonShape effective length
  let coefficient := (1.06 * ((15 * (3 / 32) / (0.7397 : ℝ)) * (50 / 193) * effective *
    exp (-0.0015 * 108))) * length^3 * exp (-(1 / 2 - effective - 0.0015) * length)
  have numberPositive : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at tail)
  have scalePositive := sieveScale_pos numberPositive
  have lengthPositive : 0 < length := by dsimp [length]; linarith only [tail]
  have effectiveLower : 0.4756659 ≤ effective := by norm_num [effective, sprintTailTerminalEffective]
  have effectiveUpper : effective ≤ 0.475666 := by norm_num [effective, sprintTailTerminalEffective]
  have effectiveNN : 0 ≤ effective := by linarith only [effectiveLower]
  have effectiveUpper' : effective ≤ 0.476 := by linarith only [effectiveUpper]
  have cutoffPositive : 0 < effective * length - 17 := by
    have compared := mul_le_mul_of_nonneg_left tail effectiveNN
    change effective * 280 ≤ effective * length at compared
    linarith only [compared, effectiveLower]
  have shortNN : 0 ≤ short := by
    have remainderNN : 0 ≤ sprintTailCoshRemainder (2.264 + log (length / 280)) := by
      apply (sprintTailCoshRemainder_pos _).le
      have position : 0 ≤ log (length / 280) :=
        log_nonneg ((le_div_iff₀ (by norm_num : (0 : ℝ) < 280)).mpr (by simpa using tail))
      linarith only [position]
    unfold short sprintTailTerminalSmallPrimeShape
    positivity
  have longNN : 0 ≤ long := by
    have coshLower (x : ℝ) : 0 ≤ cosh x - 1 := by
      rw [cosh_eq, exp_neg, ← one_div]
      have identity : (exp x + 1 / exp x) / 2 - 1 = (exp x - 1)^2 / (2 * exp x) := by
        field_simp [exp_ne_zero]
        ring
      rw [identity]
      positivity
    unfold long sprintTailTerminalLargePrimeShape
    exact add_nonneg (add_nonneg (exp_pos _).le (exp_pos _).le)
      (mul_nonneg (by positivity) (coshLower _))
  have singletonNN : 0 ≤ singleton := by unfold singleton sprintTailTerminalSingletonShape; positivity
  have massNN : 0 ≤ averagedMass * short + 0.000162 * long + singleton := by positivity
  have scaleLower := sprintTailTerminal_scale_lower tail
  have mainNormalized : tilt * (sprintTailTerminalMainPrice N averagedMass / sieveScale N) ≤
      coefficient * (averagedMass * short + 0.000162 * long + singleton) :=
    sprintTailTerminal_weightedMain_of_volume tail effectiveNN (by norm_num) massNN scaleLower
      (show sprintTailTerminalMainPrice N averagedMass ≤ _ from le_rfl)
  have shortBound : coefficient * (averagedMass * short) ≤ 1.079 :=
    sprintTailTerminal_smallPrime_weighted_le tail effectiveLower effectiveUpper
      (by norm_num) massNonnegative massUpper
  have longBound : coefficient * (0.000162 * long) ≤ 0.099 :=
    sprintTailTerminal_largePrime_weighted_le tail effectiveNN effectiveUpper'
      (by norm_num) (by norm_num) (by norm_num)
  have singleBound : coefficient * singleton ≤ 0.001 :=
    sprintTailTerminal_singleton_weighted_le tail effectiveNN effectiveUpper' (by norm_num)
  have pureMain : coefficient * (averagedMass * short + 0.000162 * long + singleton) ≤ 1.179 := by
    simp only [mul_add]
    linarith only [shortBound, longBound, singleBound]
  have scaleLowerLoose : (exp length / 6) * (0.70 / ((3 / 32) * length)) ≤ sieveScale N := by
    rw [show exp length = (N : ℝ) from exp_log (Nat.cast_pos.mpr numberPositive)]
    refine le_trans ?_ scaleLower
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (by norm_num) (by positivity)) (by positivity)
  have rawSecondaryNN : 0 ≤ sprintTailTerminalSecondaryPrice length := by
    unfold sprintTailTerminalSecondaryPrice
    positivity
  have secondaryBound : tilt * (sprintTailTerminalSecondaryPrice length / sieveScale N) ≤ 0.004 := by
    have comparison := div_le_div_of_nonneg_left rawSecondaryNN (by positivity) scaleLowerLoose
    exact (mul_le_mul_of_nonneg_left comparison (by unfold tilt; positivity)).trans
      (sprintTailTerminal_secondary_weighted tail)
  have actualBound : tilt * (actual / sieveScale N) ≤ 1.183 := by
    have monotone := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right rawBound scalePositive.le)
      (show 0 ≤ tilt by unfold tilt; positivity)
    have mainBound := mainNormalized.trans pureMain
    rw [add_div, mul_add] at monotone
    linarith only [monotone, mainBound, secondaryBound]
  rw [← mul_div_assoc] at actualBound
  exact (div_le_iff₀ scalePositive).mp actualBound

set_option linter.concreteInstances false in
/-- The late margin from the raw AP terminal estimate and its integrated
finite last-prime mass. -/
theorem sprintTail_range_margin_of_raw_terminal_AP [GeneralizedRiemannHypothesis]
    (bases : Finset ℕ) (basesPrime : ∀ p ∈ bases, p.Prime) (basesSmall : bases.card ≤ 512)
    (averagedMass : ℕ → ℝ)
    (rawBound : ∀ N : ℕ, Even N → 280 ≤ log (N : ℝ) → log (N : ℝ) ≤ 4600 →
      0 ≤ averagedMass N ∧ averagedMass N ≤ 0.003104 ∧
      |sprintTailSignedOrdinaryAPError N bases| ≤ sprintTailTerminalMainPrice N (averagedMass N) +
        sprintTailTerminalSecondaryPrice (log (N : ℝ))) :
    SprintRangeMargin 280 4600 := by
  apply sprintTail_range_margin_of_weighted_actual_AP bases basesPrime basesSmall
  intro N even tail upper
  obtain ⟨massNN, massUpper, raw⟩ := rawBound N even tail upper
  have weighted := sprintTailTerminal_weighted_error_le tail massNN massUpper raw
  have numberPositive : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at tail)
  exact weighted.trans
    (mul_le_mul_of_nonneg_right (by norm_num) (sieveScale_pos numberPositive).le)

#print axioms sprintTailTerminal_weighted_error_le
#print axioms sprintTail_range_margin_of_raw_terminal_AP

end

end UnifiedSievePilot
