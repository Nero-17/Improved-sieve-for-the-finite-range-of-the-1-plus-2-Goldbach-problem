import SprintCentralOrdinaryRankFibers
import SprintCentralOrdinaryPredecessorMass
import SprintCentralOrdinaryLastPrimeTail
import SprintTailDistributionLargeActual

namespace UnifiedSievePilot

open Finset Real ChenSections
open scoped Classical BigOperators

noncomputable section

def centralOrdinaryLateTailShape (length : ℝ) : ℝ :=
  let reach := ((3 / 32) * exp 0.0014 / log (251 : ℝ)) * length
  exp (-((0.475 - 3 * (3 / 32)) * length) / 2) +
    (1.02 * centralOrdinaryLogCountPrice ((0.475 - 3 * (3 / 32)) * length) +
      1 / (2 * ((3 / 32) * length))) * ((reach - 1)^2 / (2 * reach))

theorem centralOrdinary_late_cutoff_large {length : ℝ} (lower : 108 ≤ length) :
    4500 ≤ exp ((3 / 32) * length) := by
  have bound := (ordinaryRationalExp_sound (argument := (81 / 8 : ℚ)) (scale := 11) (terms := 10)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
  norm_num [ordinaryRationalExp, sum_range_succ, Nat.factorial] at bound
  exact (show (4500 : ℝ) ≤ exp (81 / 8) by linarith only [bound]).trans
    (exp_le_exp.mpr (by linarith only [lower]))

private theorem centralOrdinary_late_cosh_log {reach : ℝ} (positive : 0 < reach) :
    cosh (log reach) - 1 = (reach - 1)^2 / (2 * reach) := by
  rw [Real.cosh_eq, exp_log positive, exp_neg, exp_log positive]
  field_simp [positive.ne'] <;> ring

set_option maxHeartbeats 1500000 in
/-- The actual high-rank and triple non-singleton fibers past 251, before
the signed optional-child Fourier mass. -/
theorem centralOrdinary_late_largeLast_fiber [GeneralizedRiemannHypothesis] {N last : ℕ}
    (lower : 108 ≤ log (N : ℝ)) (large : 251 < last)
    (physical : last ∈ ordinaryPrimePrefix ⌊exp ((3 / 32) * log (N : ℝ))⌋₊)
    (sample : ℕ → ℝ) (unit : ∀ p, 0 ≤ sample p ∧ sample p ≤ 1) :
    let length := log (N : ℝ)
    tailDistributionNonSingletonCount N last sample ≤
      (exp (((19 / 40) / 0.998529) * length) / (last : ℝ)^3) * centralOrdinaryLateTailShape length := by
  intro length
  let effective : ℝ := (19 / 40) / 0.998529
  let cutoff := sprintTailTerminalLargePrimeCutoff length effective last
  let cutoffLogLower := (0.475 - 3 * (3 / 32)) * length
  let reach := ((3 / 32) * exp 0.0014 / log (251 : ℝ)) * length
  let predecessors := tailDistributionPredecessors length last
  let mass := ∑ block ∈ tailEvenProducts predecessors 1, 1 / (∏ p ∈ block, (p : ℝ))
  have lengthPositive : 0 < length := by dsimp only [length]; linarith only [lower]
  have prime := (mem_filter.mp physical).2.2
  have lastPositive : (0 : ℝ) < last := Nat.cast_pos.mpr prime.pos
  have lastUpper := tailDistributionLastPrime_below physical
  have cutoffPositive : 0 < cutoff := by unfold cutoff sprintTailTerminalLargePrimeCutoff; positivity
  have logLower : cutoffLogLower ≤ log cutoff := by
    convert sprintTailTerminal_largePrimeCutoff_log (effective := effective) (by norm_num [effective])
      lengthPositive.le lastPositive lastUpper using 1
    unfold cutoffLogLower
    ring
  have logLarge : 4 < cutoffLogLower := by
    dsimp only [cutoffLogLower, length]
    linarith only [lower]
  have tested (mark : ℕ) (eligible : mark = 1 ∨ mark ∈ ordinaryPrunedLowMarkIndices N)
      (word : List ℕ) (member : word ∈ tailDistributionPreviousFiber N mark last sample) :
      ((mark * word.prod : ℕ) : ℝ) ≤ cutoff := by
    have markPositive : 0 < mark := by
      rcases eligible with legal | inMarks
      · exact legal.symm ▸ Nat.zero_lt_one
      · exact (tail_distribution_lowMark_support inMarks).1.pos
    have bounds := centralOrdinary_latePhysicalFiber_cutoffs lower markPositive sample unit member
    exact bounds.2 (by omega)
  have normalized := centralOrdinary_normalized_rank_fibers (minPairs := 1) sample
    (centralOrdinary_late_cutoff_large lower) cutoffPositive logLarge logLower tested
  have harmonic := centralOrdinary_latePredecessorMass_tail lower large.le lastUpper
  have predecessorMass :
      (∑ p ∈ predecessors, 1 / (p : ℝ)) ≤ log reach := by
    rw [centralOrdinary_predecessor_harmonic_eq length last (by omega)]
    exact harmonic
  have reachPositive : 0 < reach := by
    unfold reach
    have logPositive : 0 < log (251 : ℝ) := log_pos (by norm_num)
    positivity
  have angular : mass ≤ (reach - 1)^2 / (2 * reach) :=
    (tail_even_two_angular_le predecessors predecessorMass).trans_eq (centralOrdinary_late_cosh_log reachPositive)
  have priceNonnegative :
      0 ≤ 1.02 * centralOrdinaryLogCountPrice cutoffLogLower + 1 / (2 * ((3 / 32) * length)) :=
    add_nonneg (mul_nonneg (by norm_num) (centralOrdinary_logCountPrice_nonnegative logLarge)) (by positivity)
  have paid := normalized.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left angular priceNonnegative))
  change tailDistributionNonSingletonCount N last sample / cutoff ≤ centralOrdinaryLateTailShape length at paid
  change tailDistributionNonSingletonCount N last sample ≤ cutoff * centralOrdinaryLateTailShape length
  rw [mul_comm cutoff]
  exact (div_le_iff₀ cutoffPositive).mp paid

private theorem centralOrdinary_lateTailShape_nonnegative {length : ℝ} (lower : 108 ≤ length) :
    0 ≤ centralOrdinaryLateTailShape length := by
  have lengthPositive : 0 < length := by linarith only [lower]
  have logPositive : 0 < log (251 : ℝ) := log_pos (by norm_num)
  have levelLarge : 4 < (0.475 - 3 * (3 / 32)) * length := by linarith only [lower]
  unfold centralOrdinaryLateTailShape
  dsimp only
  exact add_nonneg (exp_pos _).le (mul_nonneg
    (add_nonneg (mul_nonneg (by norm_num) (centralOrdinary_logCountPrice_nonnegative levelLarge)) (by positivity))
    (by positivity))

private theorem centralOrdinary_lateChildMass_bounds {last : ℕ} (prime : last.Prime) (large : 11 ≤ last) :
    0 ≤ sprintTailTerminalChildMass (tailLastPrimeChildren last) ∧
      sprintTailTerminalChildMass (tailLastPrimeChildren last) ≤ (centralOrdinaryClosedPrimeCount last : ℝ) := by
  have densityBounds (p : ℕ) (member : p ∈ tailLastPrimeChildren last) :
      0 ≤ ordinaryPrimeDensity p ∧ ordinaryPrimeDensity p ≤ 1 := by
    unfold ordinaryPrimeDensity
    have pLarge : (11 : ℝ) ≤ p := by exact_mod_cast (mem_filter.mp member).2.1
    exact ⟨div_nonneg (by norm_num) (by linarith only [pLarge]),
      (div_le_one (by linarith only [pLarge])).mpr (by linarith only [pLarge])⟩
  constructor
  · unfold sprintTailTerminalChildMass
    exact add_nonneg (abs_nonneg _) (sum_nonneg (fun p hp => sub_nonneg.mpr (densityBounds p hp).2))
  rw [← tail_lastPrimeHarmonicWeight_real prime large]
  unfold tailLastPrimeHarmonicWeight centralOrdinaryClosedPrimeCount
  push_cast
  have matchRange : range (last + 1) = Icc 0 last := by
    ext p
    simp only [mem_range, mem_Icc, Nat.zero_le, true_and]
    omega
  rw [matchRange]
  have mass : (0 : ℝ) ≤ ∑ p ∈ (range last).filter (fun p => 11 ≤ p ∧ p.Prime), 1 / ((p : ℝ) - 1) := by
    apply sum_nonneg
    intro p hp
    have bound : (11 : ℝ) ≤ p := by exact_mod_cast (mem_filter.mp hp).2.1
    exact div_nonneg (by norm_num) (by linarith only [bound])
  have nonnegative : 0 ≤ min 1 (∑ p ∈ (range last).filter (fun p => 11 ≤ p ∧ p.Prime), 1 / ((p : ℝ) - 1)) :=
    le_min (by norm_num) mass
  linarith only [nonnegative]

/-- Exact actual late terminal tail charge with finite prime measure.
The omitted small groups are paid separately by their exact draw means. -/
theorem centralOrdinary_late_largeLast_sum [GeneralizedRiemannHypothesis] {N : ℕ}
    (lower : 108 ≤ log (N : ℝ)) (sample : ℕ → ℝ)
    (unit : ∀ p, 0 ≤ sample p ∧ sample p ≤ 1) :
    let length := log (N : ℝ)
    let primes := (ordinaryPrimePrefix ⌊exp ((3 / 32) * length)⌋₊).filter (fun p => 251 < p)
    (∑ last ∈ primes, tailDistributionNonSingletonCount N last sample *
        sprintTailTerminalChildMass (tailLastPrimeChildren last)) ≤
      exp (((19 / 40) / 0.998529) * length) * (0.0001455 * centralOrdinaryLateTailShape length) := by
  intro length primes
  let height := exp (((19 / 40) / 0.998529) * length)
  let price := centralOrdinaryLateTailShape length
  have pricePos : 0 ≤ price := centralOrdinary_lateTailShape_nonnegative lower
  have facts (p : ℕ) (member : p ∈ primes) : p.Prime ∧ 251 < p :=
    ⟨(mem_filter.mp (mem_filter.mp member).1).2.2, (mem_filter.mp member).2⟩
  have tail := centralLastPrime_harmonic_tail primes facts
  calc
    _ ≤ ∑ p ∈ primes, (height / (p : ℝ)^3 * price) * (centralOrdinaryClosedPrimeCount p : ℝ) := by
      apply sum_le_sum
      intro p hp
      have priceBound := centralOrdinary_late_largeLast_fiber lower (facts p hp).2
        (mem_filter.mp hp).1 sample unit
      have child := centralOrdinary_lateChildMass_bounds (facts p hp).1 (by have := (facts p hp).2; omega)
      exact mul_le_mul priceBound child.2 child.1 (by positivity)
    _ = height * ((∑ p ∈ primes, (centralOrdinaryClosedPrimeCount p : ℝ) / (p : ℝ)^3) * price) := by
      rw [sum_mul, mul_sum]
      apply sum_congr rfl
      intro p _
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right tail pricePos) (exp_pos _).le

#print axioms centralOrdinary_late_largeLast_fiber
#print axioms centralOrdinary_late_largeLast_sum

end
end UnifiedSievePilot
