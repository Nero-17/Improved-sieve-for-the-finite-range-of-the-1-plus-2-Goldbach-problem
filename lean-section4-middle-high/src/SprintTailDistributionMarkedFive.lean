import SprintTailDistributionLogCount
import SprintCentralSievePrimeCount

namespace UnifiedSievePilot

open Finset Real ChenSections
open scoped Classical BigOperators

noncomputable def tailDistributionPrimeCount (cutoff : ℝ) : ℝ :=
  ((Icc 0 ⌊cutoff⌋₊).filter Nat.Prime).card

/-- Upper counting envelope specialized to lengths of all exterior marks
on the tail scale. -/
theorem tail_distribution_primeCount_large [GeneralizedRiemannHypothesis]
    {cutoff : ℝ} (cutoffLarge : 14938 ≤ cutoff) (logLarge : 105 / 4 ≤ log cutoff) :
    tailDistributionPrimeCount cutoff ≤ 1.058 * cutoff / log cutoff := by
  have logPositive : 0 < log cutoff := by linarith only [logLarge]
  have cutoffPositive : 0 < cutoff := by linarith only [cutoffLarge]
  have ratio : (1.5 : ℝ) / log cutoff ≤ 0.058 :=
    (div_le_iff₀ logPositive).mpr (by linarith only [logLarge])
  unfold tailDistributionPrimeCount
  calc
    _ ≤ cutoff / log cutoff * (1 + 1.5 / log cutoff) :=
      sprintCentralPrimeCount_upper (by linarith only [cutoffLarge])
    _ ≤ cutoff / log cutoff * 1.058 := mul_le_mul_of_nonneg_left (by linarith only [ratio]) (by positivity)
    _ = _ := by ring

noncomputable def tailMarkedEvenProducts (primes exterior : Finset ℕ) (cutoff : ℝ)
    (minPairs : ℕ := 2) :
    Finset (Σ _ : Finset ℕ, ℕ) :=
  (tailEvenProducts primes minPairs).sigma fun block =>
    exterior.filter fun q : ℕ => (q : ℝ) * (∏ p ∈ block, (p : ℝ)) ≤ cutoff

/-- Count marked products of odd rank at least five by fixing all sieving
predecessors and counting their possible exterior prime marks. -/
theorem tail_marked_odd_count [GeneralizedRiemannHypothesis] (primes exterior : Finset ℕ)
    {minPairs : ℕ}
    {height cutoff : ℝ} (heightLarge : 14938 ≤ height) (logHeight : 105 / 4 ≤ log height)
    (cutoffNonnegative : 0 ≤ cutoff) (primesPositive : ∀ p ∈ primes, 1 ≤ p)
    (allMarks : ∀ q ∈ exterior, q.Prime ∧ height < (q : ℝ)) :
    ((tailMarkedEvenProducts primes exterior cutoff minPairs).card : ℝ) ≤
      (1.058 * cutoff / log height) * (∑ block ∈ tailEvenProducts primes minPairs,
        1 / (∏ p ∈ block, (p : ℝ))) := by
  classical
  have logPositive : 0 < log height := by linarith only [logHeight]
  have heightPositive : 0 < height := by linarith only [heightLarge]
  have fiber (block : Finset ℕ) (member : block ∈ tailEvenProducts primes minPairs) :
      (((exterior.filter fun q : ℕ => (q : ℝ) * (∏ p ∈ block, (p : ℝ)) ≤ cutoff).card : ℕ) : ℝ) ≤
      (1.058 * cutoff / log height) * (1 / (∏ p ∈ block, (p : ℝ))) := by
    let choices := exterior.filter fun q : ℕ => (q : ℝ) * (∏ p ∈ block, (p : ℝ)) ≤ cutoff
    have blockSubset := mem_powerset.mp (mem_filter.mp member).1
    have productPositive : 0 < ∏ p ∈ block, (p : ℝ) :=
      prod_pos (fun p inBlock => Nat.cast_pos.mpr (primesPositive p (blockSubset inBlock)))
    let threshold := cutoff / (∏ p ∈ block, (p : ℝ))
    have thresholdNonneg : 0 ≤ threshold := div_nonneg cutoffNonnegative productPositive.le
    have choiceUpper (q : ℕ) (present : q ∈ choices) : (q : ℝ) ≤ threshold :=
      (le_div_iff₀ productPositive).mpr (mem_filter.mp present).2
    by_cases existsChoice : choices.Nonempty
    · obtain ⟨q, present⟩ := existsChoice
      have thresholdLarge := (allMarks q (mem_filter.mp present).1).2.le.trans (choiceUpper q present)
      have thresholdLog := log_le_log heightPositive thresholdLarge
      have included : choices ⊆ (Icc 0 ⌊threshold⌋₊).filter Nat.Prime := by
        intro p hp
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _, (Nat.le_floor_iff thresholdNonneg).mpr (choiceUpper p hp)⟩,
          (allMarks p (mem_filter.mp hp).1).1⟩
      have integerCard := card_le_card included
      have cardBound : (choices.card : ℝ) ≤ tailDistributionPrimeCount threshold := by
        unfold tailDistributionPrimeCount
        exact_mod_cast integerCard
      calc
        _ ≤ tailDistributionPrimeCount threshold := cardBound
        _ ≤ 1.058 * threshold / log threshold :=
          tail_distribution_primeCount_large (heightLarge.trans thresholdLarge) (logHeight.trans thresholdLog)
        _ ≤ 1.058 * threshold / log height :=
          div_le_div_of_nonneg_left (by positivity) logPositive thresholdLog
        _ = _ := by unfold threshold; ring
    · have empty : choices = ∅ := not_nonempty_iff_eq_empty.mp existsChoice
      change (choices.card : ℝ) ≤ _
      rw [empty, card_empty, Nat.cast_zero]
      positivity
  unfold tailMarkedEvenProducts
  rw [card_sigma, Nat.cast_sum]
  calc
    _ ≤ ∑ block ∈ tailEvenProducts primes minPairs, (1.058 * cutoff / log height) * (1 / (∏ p ∈ block, (p : ℝ))) :=
      sum_le_sum fiber
    _ = (1.058 * cutoff / log height) * (∑ block ∈ tailEvenProducts primes minPairs, 1 / (∏ p ∈ block, (p : ℝ))) := by
      rw [mul_sum]

#print axioms tail_marked_odd_count

end UnifiedSievePilot
