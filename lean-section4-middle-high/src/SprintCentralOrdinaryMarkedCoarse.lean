import SprintCentralOrdinaryMarkedTriples
import SprintCentralOrdinaryTripleFiber
import SprintCentralOrdinaryPairHarmonic
import SprintCentralOrdinaryLateLabel

namespace UnifiedSievePilot

open Finset Real ChenSections
open scoped Classical BigOperators

noncomputable section

/-- The harmonic alternative for the larger-mark triples. Every actual
column is charged by its physical two-prime retained product. -/
theorem centralOrdinary_markedTriple_harmonic_le [GeneralizedRiemannHypothesis]
    {N last : ℕ} (lower : 108 ≤ log (N : ℝ)) (lastLarge : 11 ≤ last)
    (sample : ℕ → ℝ) (unit : ∀ p, 0 ≤ sample p ∧ sample p ≤ 1)
    {cutoff testedCutoff : ℝ} (cutoffLarge : 4500 ≤ cutoff) (testedPositive : 0 < testedCutoff)
    (testedUpper :
      exp (((19 / 40) * log (N : ℝ) - 3 * ordinaryPhysicalLabel (log (N : ℝ)) sample last) / 0.998529) ≤
        testedCutoff) :
    let length := log (N : ℝ)
    let primes := tailDistributionPredecessors length last
    ((((tailDistributionMarkedTriples N last sample).filter (fun entry => cutoff < (entry.1 : ℝ))).card : ℝ) / 2) /
      testedCutoff ≤ (∑ p ∈ primes, 1 / (p : ℝ))^2 / (4 * log cutoff) := by
  intro length primes
  let count := (((tailDistributionMarkedTriples N last sample).filter (fun entry => cutoff < (entry.1 : ℝ))).card : ℝ)
  let mass := ∑ p ∈ primes, 1 / (p : ℝ)
  have cutoffLog : 0 < log cutoff := log_pos (by linarith only [cutoffLarge])
  have prime (p : ℕ) (member : p ∈ primes) : p.Prime :=
    (mem_filter.mp (mem_filter.mp member).1).2.2
  have positive (p : ℕ) (member : p ∈ primes) : 0 < (p : ℝ) := Nat.cast_pos.mpr (prime p member).pos
  have primeLabel (p : ℕ) (member : p ∈ primes) :
      0.998529 * log (p : ℝ) ≤ ordinaryPhysicalLabel length sample p := by
    have before := (mem_filter.mp member).2
    have primality := prime p member
    have notTwelve : p ≠ 12 := by rintro rfl; norm_num at primality
    have boundary := mem_range.mp (mem_filter.mp (mem_filter.mp member).1).1
    have inside := (Nat.le_floor_iff (exp_pos ((3 / 32) * length)).le).mp (Nat.lt_succ_iff.mp boundary)
    exact centralOrdinaryLabel_late lower (by omega) inside sample (unit p).1 (unit p).2
  let column (larger smaller : ℕ) := (ordinaryPrunedLowMarkIndices N).filter fun mark : ℕ =>
    cutoff < (mark : ℝ) ∧ ordinaryRosserPasses .upper (ordinaryPhysicalLabel length sample)
      (ordinaryMarkedLevel length mark) [larger, smaller, last]
  have oneColumn (larger : ℕ) (inLarge : larger ∈ primes) (smaller : ℕ)
      (inSmall : smaller ∈ primes.filter (· < larger)) :
      ((column larger smaller).card : ℝ) ≤
        testedCutoff / log cutoff * ((1 / (larger : ℝ)) * (1 / (smaller : ℝ))) := by
    have smallPhysical := (mem_filter.mp inSmall).1
    have bound := centralOrdinary_markedTriple_count (last := last) (scale := 0.998529)
      (by norm_num) (by norm_num) cutoffLarge (prime larger inLarge).pos (prime smaller smallPhysical).pos sample
      (primeLabel larger inLarge) (primeLabel smaller smallPhysical)
    have denominator : 0 ≤ (larger : ℝ) * (smaller : ℝ) := (mul_pos (positive _ inLarge) (positive _ smallPhysical)).le
    calc
      _ ≤ exp (((19 / 40) * length - 3 * ordinaryPhysicalLabel length sample last) / 0.998529) /
          ((larger : ℝ) * (smaller : ℝ)) / log cutoff :=
        bound.trans (div_le_div_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) cutoffLog.le)
      _ ≤ testedCutoff / ((larger : ℝ) * (smaller : ℝ)) / log cutoff :=
        div_le_div_of_nonneg_right (div_le_div_of_nonneg_right testedUpper denominator) cutoffLog.le
      _ = _ := by ring
  have countCompare := centralOrdinary_markedTriple_filter_of_columns (N := N) (last := last) sample
    (fun mark : ℕ => cutoff < (mark : ℝ))
  have pairBound := centralOrdinary_orderedPairs_mass primes (fun p => 1 / (p : ℝ)) (fun _ _ => by positivity)
  have countBound : count ≤ (testedCutoff / log cutoff) * (mass^2 / 2) := by
    calc
      _ ≤ ∑ larger ∈ primes, ∑ smaller ∈ primes.filter (· < larger), ((column larger smaller).card : ℝ) :=
        countCompare
      _ ≤ ∑ larger ∈ primes, ∑ smaller ∈ primes.filter (· < larger),
          testedCutoff / log cutoff * ((1 / (larger : ℝ)) * (1 / (smaller : ℝ))) :=
        sum_le_sum (fun larger hm => sum_le_sum (fun smaller hsmall => oneColumn larger hm smaller hsmall))
      _ = ∑ larger ∈ primes, testedCutoff / log cutoff *
          (∑ smaller ∈ primes.filter (· < larger), (1 / (larger : ℝ)) * (1 / (smaller : ℝ))) := by
        apply sum_congr rfl
        intro larger _
        rw [mul_sum]
      _ = testedCutoff / log cutoff *
          (∑ larger ∈ primes, ∑ smaller ∈ primes.filter (· < larger), (1 / (larger : ℝ)) * (1 / (smaller : ℝ))) := by
        rw [mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left pairBound (by positivity)
  change count / 2 / testedCutoff ≤ _
  calc
    _ ≤ ((testedCutoff / log cutoff) * (mass^2 / 2)) / 2 / testedCutoff :=
      div_le_div_of_nonneg_right (div_le_div_of_nonneg_right countBound (by norm_num)) testedPositive.le
    _ = _ := by unfold mass; field_simp [testedPositive.ne', cutoffLog.ne'] <;> ring

#print axioms centralOrdinary_markedTriple_harmonic_le

end
end UnifiedSievePilot
