import SprintCentralOrdinaryMarkedTriples
import SprintCentralOrdinaryTripleFiber
import SprintCentralOrdinaryTriplePairs
import SprintCentralOrdinaryLateLabel

namespace UnifiedSievePilot

open Finset Real ChenSections
open scoped Classical BigOperators

noncomputable section

/-- The larger-mark part of a fixed last-tested-prime triple is bounded
by the verified ordered-pair slope. The normalizing cutoff is any lower
allowed tested cutoff, so the same bound applies to every physical draw. -/
theorem centralOrdinary_markedTriple_largeMarks_le [GeneralizedRiemannHypothesis]
    {N last : ℕ} (lower : 108 ≤ log (N : ℝ)) (upper : log (N : ℝ) ≤ 285) (lastLarge : 11 ≤ last)
    (sample : ℕ → ℝ) (unit : ∀ p, 0 ≤ sample p ∧ sample p ≤ 1)
    {cutoff testedCutoff charge : ℝ} (cutoffLarge : 4500 ≤ cutoff)
    (testedPositive : 0 < testedCutoff)
    (testedLower : exp (((19 / 40) / 0.998529) * log (N : ℝ) - charge) ≤ testedCutoff) :
    let length := log (N : ℝ)
    let width := (((19 / 40) / 0.998529 - 21 / 80) / 3) * length
    ((((tailDistributionMarkedTriples N last sample).filter (fun entry => cutoff < (entry.1 : ℝ))).card : ℝ) / 2) /
      testedCutoff ≤
        (1.1 * 3 / 4) * exp (charge - width) * centralOrdinaryPrimeEnvelope width ^ 2 / log cutoff := by
  intro length width
  let base := exp ((3 / 32) * length)
  let limit := exp ((19 / 40) / 0.998529 * length)
  let split := exp width
  let endMark := exp ((21 / 80) * length)
  let primes := tailDistributionPredecessors length last
  let count := (((tailDistributionMarkedTriples N last sample).filter (fun entry => cutoff < (entry.1 : ℝ))).card : ℝ)
  have lengthPositive : 0 < length := by dsimp only [length]; linarith only [lower]
  have cutoffLog : 0 < log cutoff := log_pos (by linarith only [cutoffLarge])
  have splitPositive : 0 < split := exp_pos _
  have splitLarge : 2000 ≤ split := by
    have widthLarge : (153 / 20 : ℝ) ≤ width := by dsimp only [width, length]; linarith only [lower]
    have bound := (ordinaryRationalExp_sound (argument := (153 / 20 : ℚ)) (scale := 8) (terms := 10)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
    norm_num [ordinaryRationalExp, sum_range_succ, Nat.factorial] at bound
    exact (show (2000 : ℝ) ≤ exp (153 / 20) by linarith only [bound]).trans (exp_le_exp.mpr widthLarge)
  have splitBefore : split ≤ base := by
    unfold split base
    apply exp_le_exp.mpr
    dsimp only [width]
    exact mul_le_mul_of_nonneg_right (by norm_num) lengthPositive.le
  have baseLog : log base ≤ 27 := by unfold base length; rw [log_exp]; linarith only [upper]
  have prime (p : ℕ) (member : p ∈ primes) : p.Prime :=
    (mem_filter.mp (mem_filter.mp member).1).2.2
  have primeBefore (p : ℕ) (member : p ∈ primes) : (p : ℝ) ≤ base :=
    (Nat.le_floor_iff (exp_pos _).le).mp
      (Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp (mem_filter.mp member).1).1))
  have primeLabel (p : ℕ) (member : p ∈ primes) :
      0.998529 * log (p : ℝ) ≤ ordinaryPhysicalLabel length sample p := by
    have before := (mem_filter.mp member).2
    have primality := prime p member
    have notTwelve : p ≠ 12 := by rintro rfl; norm_num at primality
    exact centralOrdinaryLabel_late lower (by omega) (primeBefore p member) sample (unit p).1 (unit p).2
  have ratio : limit / testedCutoff ≤ exp charge := by
    apply (div_le_iff₀ testedPositive).mpr
    have comparison := mul_le_mul_of_nonneg_left testedLower (exp_pos charge).le
    convert comparison using 1
    rw [← exp_add]
    congr 1
    dsimp only [limit, length]
    ring
  have endIdentity : endMark = limit / split^3 := by
    unfold endMark limit split
    rw [← exp_nat_mul, ← exp_sub]
    congr 1
    dsimp only [width]
    push_cast
    ring
  let summand (larger : ℕ) := min (exp charge / split^3) (exp charge / (larger : ℝ)^3)
  let column (larger smaller : ℕ) := (ordinaryPrunedLowMarkIndices N).filter fun mark : ℕ =>
    cutoff < (mark : ℝ) ∧ ordinaryRosserPasses .upper (ordinaryPhysicalLabel length sample)
      (ordinaryMarkedLevel length mark) [larger, smaller, last]
  have oneColumn (larger : ℕ) (largeMember : larger ∈ primes)
      (smaller : ℕ) (smallMember : smaller ∈ primes.filter (· < larger)) :
      ((column larger smaller).card : ℝ) / testedCutoff ≤ summand larger / log cutoff := by
    have smallPhysical := (mem_filter.mp smallMember).1
    have bound := centralOrdinary_markedTriple_count (last := last) (scale := 0.998529)
      (by norm_num) (by norm_num) cutoffLarge (prime larger largeMember).pos (prime smaller smallPhysical).pos sample
      (primeLabel larger largeMember) (primeLabel smaller smallPhysical)
    have limitEq : exp (((19 / 40) * log (N : ℝ)) / 0.998529) = limit := by
      unfold limit length
      congr 1
      ring
    dsimp only at bound
    rw [limitEq] at bound
    have separate : ((column larger smaller).card : ℝ) ≤
        min endMark (limit / (larger : ℝ)^3) / log cutoff := by
      refine bound.trans (div_le_div_of_nonneg_right (min_le_min le_rfl (min_le_left _ _)) cutoffLog.le)
    have compared := div_le_div_of_nonneg_right separate testedPositive.le
    have divided : min endMark (limit / (larger : ℝ)^3) / testedCutoff ≤ summand larger := by
      refine le_min ?_ ?_
      · rw [endIdentity]
        have compare := div_le_div_of_nonneg_right ratio (pow_nonneg splitPositive.le 3)
        have reorder : (limit / split^3) / testedCutoff = (limit / testedCutoff) / split^3 := by ring
        exact (div_le_div_of_nonneg_right (min_le_left _ _) testedPositive.le).trans (reorder.trans_le compare)
      · have compare := div_le_div_of_nonneg_right ratio (pow_nonneg (Nat.cast_nonneg larger) 3)
        have reorder : (limit / (larger : ℝ)^3) / testedCutoff =
            (limit / testedCutoff) / (larger : ℝ)^3 := by ring
        exact (div_le_div_of_nonneg_right (min_le_right _ _) testedPositive.le).trans (reorder.trans_le compare)
    calc
      _ ≤ (min endMark (limit / (larger : ℝ)^3) / log cutoff) / testedCutoff := compared
      _ = (min endMark (limit / (larger : ℝ)^3) / testedCutoff) / log cutoff := by ring
      _ ≤ _ := div_le_div_of_nonneg_right divided cutoffLog.le
  have countCompare := centralOrdinary_markedTriple_filter_of_columns (N := N) (last := last) sample
    (fun mark : ℕ => cutoff < (mark : ℝ))
  have numerator := centralOrdinary_sharpTriple_numerator primes splitLarge splitBefore baseLog prime primeBefore
    (charge := charge)
  have combined : count / testedCutoff ≤
      (1.64 * (exp charge / split) * centralOrdinaryPrimeEnvelope (log split)^2) / log cutoff := by
    calc
      _ ≤ (∑ larger ∈ primes, ∑ smaller ∈ primes.filter (· < larger),
          ((column larger smaller).card : ℝ)) / testedCutoff :=
        div_le_div_of_nonneg_right countCompare testedPositive.le
      _ = ∑ larger ∈ primes, ∑ smaller ∈ primes.filter (· < larger),
          ((column larger smaller).card : ℝ) / testedCutoff := by simp only [sum_div]
      _ ≤ ∑ larger ∈ primes, ∑ smaller ∈ primes.filter (· < larger), summand larger / log cutoff :=
        sum_le_sum (fun larger hm => sum_le_sum (fun smaller hsmall => oneColumn larger hm smaller hsmall))
      _ ≤ _ := by simp only [← sum_div]; exact div_le_div_of_nonneg_right numerator cutoffLog.le
  change count / 2 / testedCutoff ≤ _
  have halved := div_le_div_of_nonneg_right combined (show (0 : ℝ) ≤ 2 by norm_num)
  unfold split at halved
  rw [log_exp, ← exp_sub] at halved
  have fee : (0 : ℝ) ≤ exp (charge - width) * centralOrdinaryPrimeEnvelope width ^ 2 / log cutoff := by positivity
  calc
    _ = (count / testedCutoff) / 2 := by ring
    _ ≤ (1.64 * exp (charge - width) * centralOrdinaryPrimeEnvelope width ^ 2 / log cutoff) / 2 := halved
    _ = 0.82 * (exp (charge - width) * centralOrdinaryPrimeEnvelope width ^ 2 / log cutoff) := by ring
    _ ≤ (1.1 * 3 / 4) * (exp (charge - width) * centralOrdinaryPrimeEnvelope width ^ 2 / log cutoff) :=
      mul_le_mul_of_nonneg_right (by norm_num) fee
    _ = _ := by ring

#print axioms centralOrdinary_markedTriple_largeMarks_le

end
end UnifiedSievePilot
