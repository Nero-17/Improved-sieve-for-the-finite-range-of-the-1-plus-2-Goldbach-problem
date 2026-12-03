import SprintCentralOrdinaryAPRaw
import SprintTailDistributionSupport
import SprintTailDistributionPartition
import OrdinaryStratifiedAverage

namespace UnifiedSievePilot

open Finset MeasureTheory Real

noncomputable section

private theorem centralOrdinary_log_list_prod (primes : List ℕ)
    (prime : ∀ p ∈ primes, p.Prime) :
    log (primes.prod : ℝ) = (primes.map fun p : ℕ => log (p : ℝ)).sum := by
  induction primes with
  | nil => simp
  | cons p rest recurse =>
    have before : 0 < p := (prime p (by simp)).pos
    have tailPrime (q : ℕ) (member : q ∈ rest) := prime q (List.mem_cons_of_mem _ member)
    have after : 0 < rest.prod := List.prod_pos (fun q h => (tailPrime q h).pos)
    rw [List.prod_cons, Nat.cast_mul, log_mul (Nat.cast_ne_zero.mpr before.ne')
      (Nat.cast_ne_zero.mpr after.ne'), recurse tailPrime]
    rfl

private theorem centralOrdinary_lastSorted (before suffix : List ℕ) {p : ℕ}
    (sorted : (before ++ p :: suffix).Pairwise (· ≥ ·)) :
    ∀ q ∈ suffix, q ≤ p := by
  induction before with
  | nil => exact (List.pairwise_cons.mp sorted).1
  | cons head rest recurse => exact recurse (List.pairwise_cons.mp sorted).2

private theorem centralOrdinary_logLabels_sum (word : List ℕ) (label : ℕ → ℝ) (factor : ℝ)
    (bounds : ∀ p ∈ word, factor * log (p : ℝ) ≤ label p) :
    factor * (word.map fun p : ℕ => log (p : ℝ)).sum ≤ (word.map label).sum := by
  induction word with
  | nil => simp
  | cons p remaining ih =>
    simp only [List.map_cons, List.sum_cons, mul_add]
    exact add_le_add (bounds p (by simp)) (ih (fun q member => bounds q (List.mem_cons_of_mem _ member)))

private theorem centralOrdinaryPassing_log_support {N mark : ℕ} {sample : ℕ → ℝ}
    (lower : 90 ≤ log (N : ℝ)) (markPositive : 0 < mark)
    {parity : OrdinaryParity} {level : ℝ}
    (markBound : log (mark : ℝ) ≤ (21 / 80) * log (N : ℝ))
    (levelBound : log (mark : ℝ) + level ≤ (19 / 40) * log (N : ℝ))
    {word : List ℕ} (member : word ∈ ordinaryPhysicalDivisors (log (N : ℝ)))
    (passes : ordinaryRosserPasses parity
      (fun p => ordinaryPhysicalLabel (log (N : ℝ)) sample p / log (N : ℝ))
      (level / log (N : ℝ)) word)
    (labelLower : ∀ p ∈ word, (9 / 10 : ℝ) * log (p : ℝ) ≤ ordinaryPhysicalLabel (log (N : ℝ)) sample p) :
    log ((mark * word.prod : ℕ) : ℝ) ≤ (27 / 50) * log (N : ℝ) := by
  let length := log (N : ℝ)
  have positive : 0 < length := by linarith only [lower]
  let cutoff := exp ((3 / 32) * length)
  let label (p : ℕ) := ordinaryPhysicalLabel length sample p / length
  have wordPrime (p : ℕ) (inWord : p ∈ word) : p.Prime :=
    (ordinaryPhysicalDivisors_prime member inWord).2
  have wordPositive := List.prod_pos (fun p h => (wordPrime p h).pos)
  rw [Nat.cast_mul, log_mul (Nat.cast_ne_zero.mpr markPositive.ne') (Nat.cast_ne_zero.mpr wordPositive.ne')]
  have sublist := (ordinaryPhysicalDivisors_iff_sublist length word).1 member
  have primeBound (p : ℕ) (inWord : p ∈ word) : log (p : ℝ) ≤ (3 / 32) * length := by
    have inPrimes := (Finset.mem_sort _).mp (sublist.subset inWord)
    have pBelow := Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp inPrimes).1)
    have physical := (Nat.le_floor_iff (exp_pos _).le).1 pBelow
    simpa only [log_exp] using log_le_log (Nat.cast_pos.mpr (wordPrime p inWord).pos) physical
  by_cases long : 2 ≤ word.length
  · obtain ⟨before, checked, suffix, split, shortSuffix, tested, _⟩ :=
      tail_rosser_last_tested_partition parity word long
    have sorted : word.Pairwise (· ≥ ·) := (Finset.pairwise_sort _ _).sublist sublist
    have suffixBelow := centralOrdinary_lastSorted before suffix (split ▸ sorted)
    have suffixBound : (suffix.map fun p : ℕ => log (p : ℝ)).sum ≤ log (checked : ℝ) := by
      cases suffix with
      | nil => simp only [List.map_nil, List.sum_nil]; exact log_natCast_nonneg _
      | cons last remaining =>
        have zero : remaining.length = 0 := by simp only [List.length_cons] at shortSuffix; omega
        have empty : remaining = [] := List.length_eq_zero_iff.mp zero
        subst remaining
        have lastLE : (last : ℝ) ≤ (checked : ℝ) := by exact_mod_cast suffixBelow last (by simp)
        simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] using
          log_le_log (Nat.cast_pos.mpr (wordPrime last (by simp [split])).pos) lastLE
    have actualGate : (before.map label).sum + 3 * label checked < level / length := by
      have passing : ordinaryRosserPassesFrom parity label (level / length) 1 0 (before ++ checked :: suffix) :=
        split ▸ passes
      simpa only [zero_add] using tail_rosser_gate_at_tested_letter parity label passing tested
    have beforeBound : ((9 / 10 : ℝ) / length) * (before.map fun p : ℕ => log (p : ℝ)).sum ≤
        (before.map label).sum := by
      have term (p : ℕ) (inBefore : p ∈ before) : (9 / 10 : ℝ) / length * log (p : ℝ) ≤ label p := by
        unfold label
        rw [div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right (labelLower p (by simp [split, inBefore])) positive.le
      exact centralOrdinary_logLabels_sum before label _ term
    have checkedBound : (9 / 10 : ℝ) / length * log (checked : ℝ) ≤ label checked := by
      unfold label
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (labelLower checked (by simp [split])) positive.le
    have logCheckedNonnegative := log_natCast_nonneg checked
    have fromGate : (9 / 10 : ℝ) * ((before.map fun p : ℕ => log (p : ℝ)).sum + 3 * log (checked : ℝ)) ≤ level := by
      apply (div_le_div_iff_of_pos_right positive).1
      have sumPrice := add_le_add beforeBound (mul_le_mul_of_nonneg_left checkedBound (by norm_num : (0 : ℝ) ≤ 3))
      convert (sumPrice.trans actualGate.le) using 1 <;> ring
    rw [centralOrdinary_log_list_prod word wordPrime, split, List.map_append, List.sum_append,
      List.map_cons, List.sum_cons]
    linarith only [fromGate, levelBound, suffixBound, logCheckedNonnegative, log_natCast_nonneg mark, positive]
  · cases word with
    | nil => simp only [List.prod_nil, Nat.cast_one, log_one, add_zero]; linarith only [markBound, positive]
    | cons p remainder =>
      have empty : remainder = [] := by
        apply List.length_eq_zero_iff.mp
        simp only [List.length_cons] at long
        omega
      subst remainder
      have small := primeBound p (by simp)
      simp only [List.prod_cons, List.prod_nil, mul_one]
      linarith only [small, markBound, positive]

/-- A pointwise logarithmic lower comparison for the physical labels
certifies the support level of every mark of positive acceptance probability. -/
theorem centralOrdinaryAP_support_of_labels {N mark : ℕ}
    (lower : 90 ≤ log (N : ℝ)) (markPositive : 0 < mark)
    (coordinates : Finset ℕ) (parity : OrdinaryParity) (level : ℝ)
    (markBound : log (mark : ℝ) ≤ (21 / 80) * log (N : ℝ))
    (levelBound : log (mark : ℝ) + level ≤ (19 / 40) * log (N : ℝ))
    (labelLower : ∀ word ∈ ordinaryPhysicalDivisors (log (N : ℝ)), ∀ p ∈ word, ∀ sample : ℕ → ℝ,
      (∀ q, 0 ≤ sample q ∧ sample q ≤ 1) →
        (9 / 10 : ℝ) * log (p : ℝ) ≤ ordinaryPhysicalLabel (log (N : ℝ)) sample p) :
    ∀ word ∈ ordinaryPhysicalDivisors (log (N : ℝ)),
      0 < ordinaryWordProbability coordinates parity (log (N : ℝ)) level word →
        log ((mark * word.prod : ℕ) : ℝ) ≤ (27 / 50) * log (N : ℝ) := by
  intro word member probability
  by_contra! outside
  let passes := {points : ↥coordinates → ℝ | ordinaryRosserPasses parity
    (fun p => ordinaryPhysicalLabel (log (N : ℝ)) (sieveSample coordinates points) p / log (N : ℝ))
    (level / log (N : ℝ)) word}
  have almost : ∀ᵐ points ∂uniformLabelDraws coordinates, points ∉ passes := by
    filter_upwards [ordinaryDraws_unit_ae coordinates] with points unit passing
    exact (not_le_of_gt outside) (centralOrdinaryPassing_log_support lower markPositive markBound levelBound
      member passing (fun p hp => labelLower word member p hp _ unit))
  change 0 < (uniformLabelDraws coordinates).real passes at probability
  rw [measureReal_def, measure_eq_zero_iff_ae_notMem.mpr almost, ENNReal.toReal_zero] at probability
  exact lt_irrefl _ probability

#print axioms centralOrdinaryAP_support_of_labels

end
end UnifiedSievePilot
