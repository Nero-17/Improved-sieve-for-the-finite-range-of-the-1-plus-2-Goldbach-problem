import SprintCentralOrdinaryEarlyPhysicalSingletonMarked
import SprintCentralOrdinaryLabelVolume
import Batteries.Tactic.OpenPrivate

namespace UnifiedSievePilot

open Real Finset ChenSections
open scoped Classical BigOperators

open private centralOrdinary_primeEnvelope_antitone from SprintCentralOrdinaryTriplePairs

noncomputable section

theorem centralEarly_singleton_marked_weighted [GeneralizedRiemannHypothesis] {N : ℕ}
    (lower : 90 ≤ log (N : ℝ)) (upper : log (N : ℝ) ≤ 108) :
    let length := log (N : ℝ)
    (∑ q ∈ ordinaryPrunedLowMarkIndices N, exp (-(2 / 3 : ℝ) * log (q : ℝ))) ≤
      3 * exp (((21 / 80) * length) / 3) *
        (exp (-((21 / 80) * length) / 6) + centralSingletonPrimeCoefficient (((21 / 80) * length) / 2)) := by
  intro length
  let markLog := (21 / 80 : ℝ) * length
  let shortLog := (3 / 32 : ℝ) * length
  let z := exp shortLog
  let split := exp (markLog / 2)
  let cap := exp markLog
  let weight (p : ℕ) := exp (-(2 / 3 : ℝ) * log (p : ℝ))
  let low := (ordinaryPrunedLowMarkIndices N).filter (fun q : ℕ => (q : ℝ) ≤ split)
  let high := (ordinaryPrunedLowMarkIndices N).filter (fun q : ℕ => ¬(q : ℝ) ≤ split)
  have lengthPositive : 0 < length := by dsimp only [length]; linarith only [lower]
  have splitLog : shortLog ≤ markLog / 2 := by unfold shortLog markLog; linarith only [lengthPositive.le]
  have splitOrder : z ≤ split := exp_le_exp.mpr splitLog
  have capOrder : split ≤ cap := exp_le_exp.mpr (by unfold markLog; linarith only [lengthPositive.le])
  have zLarge : 500 ≤ z := (by norm_num : (500 : ℝ) ≤ 4607).trans
    (centralOrdinaryLabel_cutoff_bounds lower upper).1
  have lowIncluded : low ⊆ (Ioc ⌊z⌋₊ ⌊split⌋₊).filter Nat.Prime := by
    intro q mem
    obtain ⟨mark, bounded⟩ := mem_filter.mp mem
    obtain ⟨prime, left, _⟩ := tail_distribution_lowMark_support mark
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(Nat.floor_lt (exp_pos _).le).mpr left, Nat.le_floor bounded⟩, prime⟩
  have highIncluded : high ⊆ (Ioc ⌊split⌋₊ ⌊cap⌋₊).filter Nat.Prime := by
    intro q mem
    obtain ⟨mark, above⟩ := mem_filter.mp mem
    obtain ⟨prime, _, bounded⟩ := tail_distribution_lowMark_support mark
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(Nat.floor_lt (exp_pos _).le).mpr (lt_of_not_ge above),
      Nat.le_floor bounded⟩, prime⟩
  have lowPrice : centralSingletonPrimeCoefficient shortLog ≤ 1 := by
    have low : (8 : ℝ) ≤ shortLog := by dsimp only [shortLog, length]; linarith only [lower]
    exact (centralOrdinary_primeEnvelope_antitone (by norm_num : (0 : ℝ) < 8) low).trans
      (by norm_num [centralOrdinaryPrimeEnvelope])
  have lowCount : (∑ q ∈ low, weight q) ≤ 3 * exp (markLog / 6) := by
    have envelope (x : ℝ) (inside : x ∈ Set.Icc z split) : tailDistributionPrimeCount x ≤ 1 * x := by
      have logLower := log_le_log (exp_pos shortLog) inside.1
      rw [show log z = shortLog by exact log_exp _] at logLower
      exact (centralEarly_single_prime_prefix_linear (by unfold shortLog; positivity) (zLarge.trans inside.1) logLower).trans
        (mul_le_mul_of_nonneg_right lowPrice (by linarith only [zLarge.trans inside.1]))
    have paid := centralSingleton_outer_prime_sum (exp_pos shortLog) splitOrder (by norm_num : (0 : ℝ) ≤ 1) envelope
    refine (sum_le_sum_of_subset_of_nonneg lowIncluded (fun p _ _ => (exp_pos _).le)).trans (paid.trans_eq ?_)
    unfold split
    rw [log_exp]
    ring_nf
  have pricePositive := (centralSingleton_primeCoeff_positive (show 0 < markLog / 2 by unfold markLog; positivity)).le
  have highCount : (∑ q ∈ high, weight q) ≤
      3 * centralSingletonPrimeCoefficient (markLog / 2) * exp (markLog / 3) := by
    have envelope (x : ℝ) (inside : x ∈ Set.Icc split cap) :
        tailDistributionPrimeCount x ≤ centralSingletonPrimeCoefficient (markLog / 2) * x := by
      have logLower := log_le_log (exp_pos (markLog / 2)) inside.1
      rw [show log split = markLog / 2 by exact log_exp _] at logLower
      exact centralEarly_single_prime_prefix_linear (by unfold markLog; positivity)
        ((zLarge.trans splitOrder).trans inside.1) logLower
    have paid := centralSingleton_outer_prime_sum (exp_pos (markLog / 2)) capOrder pricePositive envelope
    refine (sum_le_sum_of_subset_of_nonneg highIncluded (fun p _ _ => (exp_pos _).le)).trans (paid.trans_eq ?_)
    unfold cap
    rw [log_exp]
    ring_nf
  calc
    _ = (∑ q ∈ low, weight q) + (∑ q ∈ high, weight q) :=
      (sum_filter_add_sum_filter_not _ (fun q : ℕ => (q : ℝ) ≤ split) weight).symm
    _ ≤ 3 * exp (markLog / 6) + 3 * centralSingletonPrimeCoefficient (markLog / 2) * exp (markLog / 3) :=
      add_le_add lowCount highCount
    _ = _ := by
      change _ = 3 * exp (markLog / 3) * (exp (-markLog / 6) + centralSingletonPrimeCoefficient (markLog / 2))
      rw [mul_add, mul_assoc 3 (exp (markLog / 3)), ← exp_add]
      have simplify : markLog / 3 + -markLog / 6 = markLog / 6 := by ring
      rw [simplify]
      ring

theorem centralEarly_actual_marked_singleton [GeneralizedRiemannHypothesis] {N : ℕ}
    (lower : 90 ≤ log (N : ℝ)) (upper : log (N : ℝ) ≤ 108)
    (sample : ℕ → ℝ) (unit : ∀ p, 0 ≤ sample p ∧ sample p ≤ 1) :
    let length := log (N : ℝ)
    let width := centralEarlySingletonWidth length
    let P := centralSingletonPrimeCoefficient width
    (∑ r ∈ centralSingletonCoordinates length, (tailDistributionSingletonMarkCount N r sample : ℝ) *
      sprintTailTerminalChildMass (tailLastPrimeChildren r)) / 2 ≤
      exp (centralEarlySingletonEffective * length - width) *
        ((3 / 4) * P * (P + exp (-width)) *
          (exp (-((21 / 80) * length) / 6) + centralSingletonPrimeCoefficient (((21 / 80) * length) / 2))) := by
  intro length width P
  let front := P * (P + exp (-width)) / 2 * exp ((2 / 3) * (centralEarlySingletonEffective * length))
  let weight (q : ℕ) := exp (-(2 / 3 : ℝ) * log (q : ℝ))
  have pPositive : 0 < P := centralSingleton_primeCoeff_positive
    ((by norm_num : (0 : ℝ) < 6.4).trans_le (centralEarly_single_width_bound lower))
  have frontNonnegative : 0 ≤ front := by unfold front; positivity
  rw [centralSingleton_marked_mass_transpose]
  have individual := sum_le_sum (s := ordinaryPrunedLowMarkIndices N)
    (fun q hq => centralEarly_singleton_marked_fixed_le lower upper hq sample unit)
  change _ ≤ ∑ q ∈ ordinaryPrunedLowMarkIndices N, front * weight q at individual
  rw [← mul_sum] at individual
  have outer := centralEarly_singleton_marked_weighted lower upper
  refine (div_le_div_of_nonneg_right
    (individual.trans (mul_le_mul_of_nonneg_left outer frontNonnegative)) (by norm_num)).trans_eq ?_
  have exponential : exp ((2 / 3) * (centralEarlySingletonEffective * length)) *
      exp (((21 / 80) * length) / 3) = exp (centralEarlySingletonEffective * length - width) := by
    rw [← exp_add]
    congr 1
    unfold width centralEarlySingletonWidth
    ring
  unfold front
  rw [← exponential]
  ring

#print axioms centralEarly_actual_marked_singleton

end
end UnifiedSievePilot
