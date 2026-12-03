import SprintCentralOrdinaryEarlyDraw
import SprintCentralOrdinaryEarlyFrozenRate
import SprintCentralOrdinaryLateElementary
import SprintCentralOrdinaryLabelVolume
import Batteries.Tactic.OpenPrivate

namespace UnifiedSievePilot

open Finset Real ChenSections
open scoped Classical BigOperators

open private centralOrdinary_primeEnvelope_antitone centralOrdinary_primeEnvelope_nonneg
  from SprintCentralOrdinaryTriplePairs

noncomputable section

def centralEarlyPhysicalMarkThreshold (length : ℝ) (r : ℕ) : ℝ :=
  max ((centralEarlyTestedSlope : ℝ) * length - (centralLastPrimeMaxCharge r : ℝ) -
    2 * ((3 / 32 : ℝ) * length) - 4) ((3 / 32 : ℝ) * length)

def centralEarlyPhysicalElementaryPrice (r : ℕ) : ℝ :=
  let residual : ℚ := centralEarlyTestedSlope * 90 - centralLastPrimeMaxCharge r
  let cutoffPrice := centralEarlyPrimeDensityPrice (centralEarlyFrozenCutoff : ℝ)
  exp (((3 * centralEarlyFrozenCutoff - residual : ℚ) : ℝ)) * cutoffPrice ^ 3 / 6 +
    exp (-4) * centralEarlyPrimeDensityPrice (centralEarlyFrozenThreshold r : ℝ) *
      cutoffPrice ^ 2 / 4

private theorem centralEarly_envelope_eq (height : ℝ) :
    centralEarlyPrimeDensityPrice height = centralOrdinaryPrimeEnvelope height := rfl

/-- Actual root triples and small exterior marks, with each positive
normalized contribution frozen at the beginning of the early interval. -/
theorem centralEarly_actual_smallRanks [GeneralizedRiemannHypothesis] {N r : ℕ}
    (lower : 90 ≤ log (N : ℝ)) (upper : log (N : ℝ) ≤ 108)
    (member : r ∈ tailLastPrimeFinite) (sample : ℕ → ℝ)
    (unit : 0 ≤ sample r ∧ sample r ≤ 1) :
    let length := log (N : ℝ)
    let tested := centralOrdinaryEarlyDrawCutoff length r (sample r)
    ((tailDistributionRootTriples N r sample).card : ℝ) +
      (((tailDistributionMarkedTriples N r sample).filter
        (fun entry => (entry.1 : ℝ) ≤ exp (centralEarlyPhysicalMarkThreshold length r))).card : ℝ) / 2 ≤
      tested * centralEarlyPhysicalElementaryPrice r := by
  intro length tested
  let cutoff := (3 / 32 : ℝ) * length
  let charge := (centralLastPrimeMaxCharge r : ℝ)
  let residual := (centralEarlyTestedSlope : ℝ) * length - charge
  let markLevel := residual - 2 * cutoff - 4
  let oldCutoff := (centralEarlyFrozenCutoff : ℝ)
  let oldMark := (centralEarlyFrozenThreshold r : ℝ)
  let oldRootExponent := ((3 * centralEarlyFrozenCutoff -
    (centralEarlyTestedSlope * 90 - centralLastPrimeMaxCharge r) : ℚ) : ℝ)
  let P := centralOrdinaryPrimeEnvelope
  have cutoffPositive : 0 < cutoff := by dsimp only [cutoff, length]; linarith only [lower]
  have oldCutoffPositive : 0 < oldCutoff := by norm_num [oldCutoff, centralEarlyFrozenCutoff]
  have oldCutoffLE : oldCutoff ≤ cutoff := by
    dsimp only [oldCutoff, cutoff, length]
    norm_num [centralEarlyFrozenCutoff]
    linarith only [lower]
  have shortBound := centralOrdinary_primeEnvelope_antitone oldCutoffPositive oldCutoffLE
  have oldShortNN : 0 ≤ P oldCutoff := centralOrdinary_primeEnvelope_nonneg oldCutoffPositive
  have oldMarkPositive : 0 < oldMark := by
    unfold oldMark centralEarlyFrozenThreshold
    push_cast
    exact oldCutoffPositive.trans_le (le_max_right _ _)
  have testedPositive : 0 < tested := exp_pos _
  have residualLE : exp residual ≤ tested := by
    have bound := centralOrdinary_early_drawCutoff_log (length := length) member unit
    have ready : residual ≤ log tested := by
      simpa only [residual, centralEarlyTestedSlope, Rat.cast_div, Rat.cast_ofNat, Rat.cast_ofScientific,
        charge] using bound
    exact (exp_le_exp.mpr ready).trans_eq (exp_log testedPositive)
  have endpointLarge : 2000 ≤ exp cutoff :=
    (by norm_num : (2000 : ℝ) ≤ 4607).trans (centralOrdinaryLabel_cutoff_bounds lower upper).1
  have preceding : ((tailDistributionPredecessors length r).card : ℝ) ≤ exp cutoff * P oldCutoff := by
    have inclusion : tailDistributionPredecessors length r ⊆ (Icc 0 ⌊exp cutoff⌋₊).filter Nat.Prime := by
      intro p hp
      obtain ⟨inRange, _, prime⟩ := mem_filter.mp (mem_filter.mp hp).1
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _, Nat.lt_succ_iff.mp (mem_range.mp inRange)⟩, prime⟩
    have value := centralOrdinary_primeCount_from2000 endpointLarge
    rw [log_exp] at value
    refine (Nat.cast_le.mpr (card_le_card inclusion)).trans (value.trans ?_)
    calc
      _ = exp cutoff * P cutoff := by unfold P centralOrdinaryPrimeEnvelope; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left shortBound (exp_pos _).le
  have rootBound : ((tailDistributionRootTriples N r sample).card : ℝ) ≤
      tested * (exp oldRootExponent * (P oldCutoff)^3 / 6) := by
    have counting := (centralOrdinary_rootTriple_factorial_count (N := N) (last := r) sample).trans
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) preceding 3) (by norm_num))
    have exponentBound : 3 * cutoff - residual ≤ oldRootExponent := by
      unfold cutoff residual charge oldRootExponent centralEarlyTestedSlope centralEarlyFrozenCutoff
      push_cast
      dsimp only [length]
      linarith only [lower]
    have amplified : exp cutoff ^ 3 ≤ tested * exp oldRootExponent := by
      calc
        _ = exp residual * exp (3 * cutoff - residual) := by
          rw [← exp_nat_mul, ← exp_add]; congr 1; push_cast; ring
        _ ≤ _ := mul_le_mul residualLE (exp_le_exp.mpr exponentBound) (exp_pos _).le testedPositive.le
    refine counting.trans ?_
    rw [mul_pow]
    calc
      _ ≤ (tested * exp oldRootExponent) * (P oldCutoff)^3 / 6 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right amplified (pow_nonneg oldShortNN _)) (by norm_num)
      _ = _ := by ring
  have markBound :
      (((tailDistributionMarkedTriples N r sample).filter
        (fun entry => (entry.1 : ℝ) ≤ exp (centralEarlyPhysicalMarkThreshold length r))).card : ℝ) / 2 ≤
      tested * (exp (-4) * P oldMark * (P oldCutoff)^2 / 4) := by
    change (((tailDistributionMarkedTriples N r sample).filter
      (fun entry => (entry.1 : ℝ) ≤ exp (max markLevel cutoff))).card : ℝ) / 2 ≤ _
    by_cases small : markLevel ≤ cutoff
    · rw [max_eq_right small]
      have empty : ((tailDistributionMarkedTriples N r sample).filter
          (fun entry => (entry.1 : ℝ) ≤ exp cutoff)) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro entry included
        rcases entry with ⟨mark, word⟩
        have physical := (tailDistributionMarkedFiber_mem.mp (mem_filter.mp (mem_filter.mp included).1).1).1
        exact (not_le_of_gt (tail_distribution_lowMark_support physical).2.1) (mem_filter.mp included).2
      rw [empty, card_empty, Nat.cast_zero, zero_div]
      have nonnegative := centralOrdinary_primeEnvelope_nonneg oldMarkPositive
      positivity
    have cutoffLE : cutoff ≤ markLevel := le_of_not_ge small
    rw [max_eq_left cutoffLE]
    have markLevelPositive := cutoffPositive.trans_le cutoffLE
    have oldToCurrent : oldMark ≤ markLevel := by
      unfold oldMark centralEarlyFrozenThreshold centralEarlyFrozenCutoff
      push_cast
      apply max_le
      · unfold markLevel residual cutoff charge centralEarlyTestedSlope
        dsimp only [length]
        linarith only [lower]
      · simpa [oldCutoff, centralEarlyFrozenCutoff] using oldCutoffLE.trans cutoffLE
    have upperPi := centralOrdinary_primeCount_from2000 (endpointLarge.trans (exp_le_exp.mpr cutoffLE))
    rw [log_exp] at upperPi
    have markPi : (((Icc 0 ⌊exp markLevel⌋₊).filter Nat.Prime).card : ℝ) ≤ exp markLevel * P oldMark := by
      refine upperPi.trans ?_
      calc
        _ = exp markLevel * P markLevel := by unfold P centralOrdinaryPrimeEnvelope; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (centralOrdinary_primeEnvelope_antitone oldMarkPositive oldToCurrent)
          (exp_pos _).le
    have cardBound := (centralOrdinary_smallMarkedTriple_pair_count (N := N) (last := r) sample
      (exp markLevel)).trans (mul_le_mul
        (div_le_div_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) preceding 2) (by norm_num))
        markPi (Nat.cast_nonneg _) (by positivity))
    have ratios : exp cutoff ^ 2 * exp markLevel ≤ tested * exp (-4) := by
      calc
        _ = exp residual * exp (-4) := by
          rw [← exp_nat_mul, ← exp_add, ← exp_add]
          congr 1
          unfold markLevel
          push_cast
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_right residualLE (exp_pos _).le
    refine (div_le_div_of_nonneg_right cardBound (by norm_num)).trans ?_
    rw [mul_pow]
    calc
      _ = (exp cutoff ^ 2 * exp markLevel) * (P oldMark * (P oldCutoff)^2 / 4) := by ring
      _ ≤ _ := by
        have nonnegative := centralOrdinary_primeEnvelope_nonneg oldMarkPositive
        exact (mul_le_mul_of_nonneg_right ratios (by positivity)).trans_eq (by ring)
  refine (add_le_add rootBound markBound).trans_eq ?_
  unfold centralEarlyPhysicalElementaryPrice
  simp only [centralEarly_envelope_eq]
  dsimp only [oldRootExponent, oldMark, oldCutoff, P]
  ring

#print axioms centralEarly_actual_smallRanks

end
end UnifiedSievePilot
