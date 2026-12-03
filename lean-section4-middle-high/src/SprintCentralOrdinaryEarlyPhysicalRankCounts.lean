import SprintCentralOrdinaryEarlyDraw
import SprintCentralOrdinaryEarlyRankFive
import SprintCentralOrdinaryEarlyOtherCharges
import SprintCentralOrdinaryRankFibers
import SprintCentralOrdinaryLargeLast
import SprintTailDistributionChargeCap
import Batteries.Tactic.OpenPrivate

namespace UnifiedSievePilot

open Finset Real ChenSections ChenSections.MiddleRevised ChenSections.SectionFour
open scoped Classical BigOperators

open private tail_finiteLastCharge_checked from SprintTailDistributionChargeCap
open private centralOrdinary_lateChildMass_bounds from SprintCentralOrdinaryLargeLast

noncomputable section

theorem centralEarly_predecessor_harmonic_le {length : ℝ} (lower : 90 ≤ length) (upper : length ≤ 108)
    {r : ℕ} (large : 7 < r) (inside : (r : ℝ) ≤ exp ((3 / 32) * length)) :
    (∑ p ∈ tailDistributionPredecessors length r, 1 / (p : ℝ)) ≤
      centralEarlyHarmonicEnvelope length - (tailLastPrimeReciprocalPrefix r : ℝ) := by
  rw [centralOrdinary_predecessor_harmonic_eq length r large, centralOrdinary_lastPrimePrefix_eq]
  have source := centralEarlyHarmonic_le lower upper
  change centralHarmonicPrefix (exp ((3 / 32) * length)) ≤ _ at source
  linarith only [source, centralHarmonicPrefix_add_mass inside]

theorem centralEarly_finite_last_inside {length : ℝ} (lower : 90 ≤ length) (upper : length ≤ 108)
    {r : ℕ} (member : r ∈ tailLastPrimeFinite) :
    r ∈ ordinaryPrimePrefix ⌊exp ((3 / 32) * length)⌋₊ := by
  obtain ⟨bounded, large, prime⟩ := mem_filter.mp member
  have lastReal : (r : ℝ) ≤ 251 := by
    exact_mod_cast (show r ≤ 251 by have := mem_range.mp bounded; omega)
  have height := (centralOrdinaryLabel_cutoff_bounds lower upper).1
  exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor
    (lastReal.trans ((by norm_num : (251 : ℝ) ≤ 4607).trans height)))), by omega, prime⟩

theorem centralEarly_frozen_residual_positive {r : ℕ} (member : r ∈ tailLastPrimeFinite) :
    4 < ((centralEarlyTestedSlope * 90 - centralLastPrimeMaxCharge r : ℚ) : ℝ) := by
  have charge := (Rat.cast_le (K := ℝ)).mpr (tail_finiteLastCharge_checked ⟨r, member⟩).2
  push_cast at charge ⊢
  norm_num [centralEarlyTestedSlope] at *
  linarith only [charge]

theorem centralEarly_frozen_densityPrice_eq {r : ℕ} (member : r ∈ tailLastPrimeFinite) :
    (centralEarlyRankFiveDensity r : ℝ) =
      1.02 * centralOrdinaryLogCountPrice ((centralEarlyTestedSlope * 90 - centralLastPrimeMaxCharge r : ℚ) : ℝ) +
        1 / (2 * (centralEarlyFrozenCutoff : ℝ)) := by
  rw [centralOrdinary_logCountPrice_eq (centralEarly_frozen_residual_positive member)]
  unfold centralEarlyRankFiveDensity
  push_cast
  ring

/-- Actual high ranks in the early interval, with the decreasing count
coefficients frozen at the manuscript's left endpoint. -/
theorem centralEarly_actual_rankFive [GeneralizedRiemannHypothesis] {N r : ℕ}
    (lower : 90 ≤ log (N : ℝ)) (upper : log (N : ℝ) ≤ 108)
    (member : r ∈ tailLastPrimeFinite) (sample : ℕ → ℝ)
    (unit : ∀ p, 0 ≤ sample p ∧ sample p ≤ 1) :
    let length := log (N : ℝ)
    let tested := centralOrdinaryEarlyDrawCutoff length r (sample r)
    ((tailDistributionUnmarkedRank N r 2 sample).card : ℝ) +
      ((tailDistributionMarkedRank N r 2 sample).card : ℝ) / 2 ≤
        tested * (exp (((-(centralEarlyTestedSlope * 90 - centralLastPrimeMaxCharge r) / 2) : ℚ) : ℝ) +
          (centralEarlyRankFiveDensity r : ℝ) *
            sprintTailCoshRemainder (centralEarlyHarmonicEnvelope length -
              (tailLastPrimeReciprocalPrefix r : ℝ))) := by
  intro length tested
  let residual := ((centralEarlyTestedSlope * 90 - centralLastPrimeMaxCharge r : ℚ) : ℝ)
  let height := exp ((3 / 32) * length)
  have heightLarge : 4500 ≤ height := (by norm_num : (4500 : ℝ) ≤ 4607).trans
    (centralOrdinaryLabel_cutoff_bounds lower upper).1
  have heightLogPositive : 0 < (3 / 32 : ℝ) * length := by dsimp only [length]; linarith only [lower]
  have testedPositive : 0 < tested := exp_pos _
  have residualLarge : 4 < residual := centralEarly_frozen_residual_positive member
  have drawn := centralOrdinary_early_drawCutoff_log (length := length) member (unit r)
  have residualBound : residual ≤ log tested := by
    refine le_trans ?_ drawn
    unfold residual centralEarlyTestedSlope
    push_cast
    dsimp only [length]
    linarith only [lower]
  have eligible (mark : ℕ) (physical : mark = 1 ∨ mark ∈ ordinaryPrunedLowMarkIndices N)
      (word : List ℕ) (inFiber : word ∈ tailDistributionPreviousFiber N mark r sample) :
      ((mark * word.prod : ℕ) : ℝ) ≤ tested := by
    have markPositive : 0 < mark := by
      rcases physical with rfl | marked
      · decide
      · exact (tail_distribution_lowMark_support marked).1.pos
    exact centralOrdinary_early_drawCutoff_tested lower upper markPositive sample unit inFiber
  have normalized := centralOrdinary_normalized_rank_fibers (minPairs := 2) sample
    heightLarge testedPositive residualLarge residualBound eligible
  have support := centralEarly_finite_last_inside lower upper member
  have lastLarge : 7 < r := (mem_filter.mp support).2.1
  have angular := tail_even_four_angular_le (tailDistributionPredecessors length r)
    (centralEarly_predecessor_harmonic_le lower upper lastLarge (tailDistributionLastPrime_below support))
  have angularNonnegative : 0 ≤ sprintTailCoshRemainder
      (centralEarlyHarmonicEnvelope length - (tailLastPrimeReciprocalPrefix r : ℝ)) :=
    (sum_nonneg (fun _ _ => by positivity)).trans angular
  have coefficientNonnegative : 0 ≤ 1.02 * centralOrdinaryLogCountPrice residual +
      1 / (2 * ((3 / 32) * length)) :=
    add_nonneg (mul_nonneg (by norm_num) (centralOrdinary_logCountPrice_nonnegative residualLarge)) (by positivity)
  have frozen : 1.02 * centralOrdinaryLogCountPrice residual + 1 / (2 * ((3 / 32) * length)) ≤
      (centralEarlyRankFiveDensity r : ℝ) := by
    rw [centralEarly_frozen_densityPrice_eq member]
    apply add_le_add le_rfl
    apply div_le_div_of_nonneg_left (by norm_num) (by norm_num [centralEarlyFrozenCutoff])
    push_cast
    dsimp only [length]
    norm_num [centralEarlyFrozenCutoff]
    linarith only [lower]
  have done := normalized.trans
    (add_le_add le_rfl ((mul_le_mul_of_nonneg_left angular coefficientNonnegative).trans
      (mul_le_mul_of_nonneg_right frozen angularNonnegative)))
  rw [mul_comm tested]
  dsimp only [residual] at done
  push_cast at done
  push_cast
  exact (div_le_iff₀ testedPositive).mp done

#print axioms centralEarly_actual_rankFive

def centralEarlyPhysicalTailPrice (length : ℝ) : ℝ :=
  exp ((-centralEarlyTailSupport * 45 : ℚ) : ℝ) +
    (centralEarlyTailDensity : ℝ) *
      (cosh (centralEarlyHarmonicEnvelope length - (tailLastPrimeReciprocalPrefix 251 : ℝ)) - 1)

theorem centralEarly_frozen_tailDensity_eq :
    (centralEarlyTailDensity : ℝ) =
      1.02 * centralOrdinaryLogCountPrice ((centralEarlyTailSupport * 90 : ℚ) : ℝ) +
        1 / (2 * (centralEarlyFrozenCutoff : ℝ)) := by
  rw [centralOrdinary_logCountPrice_eq (by norm_num [centralEarlyTailSupport])]
  unfold centralEarlyTailDensity
  push_cast
  ring

theorem centralEarlyPhysicalTailPrice_nonnegative (length : ℝ) :
    0 ≤ centralEarlyPhysicalTailPrice length := by
  unfold centralEarlyPhysicalTailPrice
  exact add_nonneg (exp_pos _).le (mul_nonneg (by norm_num [centralEarlyTailDensity,
    centralEarlyTailSupport, centralEarlyFrozenCutoff]) (sub_nonneg.mpr (one_le_cosh _)))

theorem centralEarly_actual_largeLast_fiber [GeneralizedRiemannHypothesis] {N r : ℕ}
    (lower : 90 ≤ log (N : ℝ)) (upper : log (N : ℝ) ≤ 108) (large : 251 < r)
    (inside : r ∈ ordinaryPrimePrefix ⌊exp ((3 / 32) * log (N : ℝ))⌋₊)
    (sample : ℕ → ℝ) (unit : ∀ p, 0 ≤ sample p ∧ sample p ≤ 1) :
    let length := log (N : ℝ)
    tailDistributionNonSingletonCount N r sample ≤
      (exp (((19 / 40) / 0.9963) * length) / (r : ℝ)^3) * centralEarlyPhysicalTailPrice length := by
  intro length
  let effective : ℝ := (19 / 40) / 0.9963
  let cutoff := sprintTailTerminalLargePrimeCutoff length effective r
  let anchor := ((centralEarlyTailSupport * 90 : ℚ) : ℝ)
  let height := exp ((3 / 32) * length)
  have lengthPositive : 0 < length := by dsimp only [length]; linarith only [lower]
  have lastPositive : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
  have lastUpper := tailDistributionLastPrime_below inside
  have cutoffPositive : 0 < cutoff := by unfold cutoff sprintTailTerminalLargePrimeCutoff; positivity
  have logLower : anchor ≤ log cutoff := by
    have estimate := sprintTailTerminal_largePrimeCutoff_log (effective := effective) (by norm_num [effective])
      lengthPositive.le lastPositive lastUpper
    apply le_trans _ estimate
    unfold anchor length
    norm_num [centralEarlyTailSupport]
    linarith only [lower]
  have logLarge : 4 < anchor := by norm_num [anchor, centralEarlyTailSupport]
  have heightLarge : 4500 ≤ height := (by norm_num : (4500 : ℝ) ≤ 4607).trans
    (centralOrdinaryLabel_cutoff_bounds lower upper).1
  have tested (mark : ℕ) (physical : mark = 1 ∨ mark ∈ ordinaryPrunedLowMarkIndices N)
      (word : List ℕ) (inFiber : word ∈ tailDistributionPreviousFiber N mark r sample) :
      ((mark * word.prod : ℕ) : ℝ) ≤ cutoff := by
    have markPositive : 0 < mark := by
      rcases physical with rfl | marked
      · decide
      · exact (tail_distribution_lowMark_support marked).1.pos
    exact (centralOrdinary_earlyPhysicalFiber_cutoffs lower upper markPositive sample unit inFiber).2 (by omega)
  have normalized := centralOrdinary_normalized_rank_fibers (minPairs := 1) sample
    heightLarge cutoffPositive logLarge logLower tested
  have harmonic := centralEarly_predecessor_harmonic_le lower upper (show 7 < r by omega) lastUpper
  have bigger := (Rat.cast_le (K := ℝ)).mpr (centralLast_reciprocal_monotone large.le)
  have angular := tail_even_two_angular_le (tailDistributionPredecessors length r)
    (harmonic.trans (sub_le_sub_left bigger _))
  have coefficientNonnegative : 0 ≤ 1.02 * centralOrdinaryLogCountPrice anchor +
      1 / (2 * ((3 / 32) * length)) :=
    add_nonneg (mul_nonneg (by norm_num) (centralOrdinary_logCountPrice_nonnegative logLarge)) (by positivity)
  have coefficientUpper : 1.02 * centralOrdinaryLogCountPrice anchor + 1 / (2 * ((3 / 32) * length)) ≤
      (centralEarlyTailDensity : ℝ) := by
    rw [centralEarly_frozen_tailDensity_eq]
    apply add_le_add le_rfl
    apply div_le_div_of_nonneg_left (by norm_num) (by norm_num [centralEarlyFrozenCutoff])
    dsimp only [length]
    norm_num [centralEarlyFrozenCutoff]
    linarith only [lower]
  have paid := normalized.trans
    (add_le_add le_rfl ((mul_le_mul_of_nonneg_left angular coefficientNonnegative).trans
      (mul_le_mul_of_nonneg_right coefficientUpper (sub_nonneg.mpr (one_le_cosh _)))))
  have anchorExact : exp (-anchor / 2) = exp ((-centralEarlyTailSupport * 45 : ℚ) : ℝ) := by
    congr 1
    dsimp only [anchor]
    push_cast
    ring
  rw [anchorExact] at paid
  change tailDistributionNonSingletonCount N r sample ≤ cutoff * centralEarlyPhysicalTailPrice length
  rw [mul_comm cutoff]
  apply (div_le_iff₀ cutoffPositive).mp
  exact paid

theorem centralEarly_actual_largeLast_sum [GeneralizedRiemannHypothesis] {N : ℕ}
    (lower : 90 ≤ log (N : ℝ)) (upper : log (N : ℝ) ≤ 108)
    (sample : ℕ → ℝ) (unit : ∀ p, 0 ≤ sample p ∧ sample p ≤ 1) :
    let length := log (N : ℝ)
    let large := (ordinaryPrimePrefix ⌊exp ((3 / 32) * length)⌋₊).filter (251 < ·)
    (∑ p ∈ large, tailDistributionNonSingletonCount N p sample *
        sprintTailTerminalChildMass (tailLastPrimeChildren p)) ≤
      exp (((19 / 40) / 0.9963) * length) * (0.0001455 * centralEarlyPhysicalTailPrice length) := by
  intro length large
  let height := exp (((19 / 40) / 0.9963) * length)
  let price := centralEarlyPhysicalTailPrice length
  have pricePos : 0 ≤ price := centralEarlyPhysicalTailPrice_nonnegative length
  have facts (p : ℕ) (member : p ∈ large) : p.Prime ∧ 251 < p :=
    ⟨(mem_filter.mp (mem_filter.mp member).1).2.2, (mem_filter.mp member).2⟩
  have tail := centralLastPrime_harmonic_tail large facts
  calc
    _ ≤ ∑ p ∈ large, (height / (p : ℝ)^3 * price) * (centralOrdinaryClosedPrimeCount p : ℝ) := by
      apply sum_le_sum
      intro p hp
      have priceBound := centralEarly_actual_largeLast_fiber lower upper (facts p hp).2
        (mem_filter.mp hp).1 sample unit
      have child := centralOrdinary_lateChildMass_bounds (facts p hp).1 (by have := (facts p hp).2; omega)
      exact mul_le_mul priceBound child.2 child.1 (by positivity)
    _ = height * ((∑ p ∈ large, (centralOrdinaryClosedPrimeCount p : ℝ) / (p : ℝ)^3) * price) := by
      rw [sum_mul, mul_sum]
      apply sum_congr rfl
      intro p _
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right tail pricePos) (exp_pos _).le

#print axioms centralEarly_actual_largeLast_sum

end
end UnifiedSievePilot
