import OrdinaryTerminalRestore
import OrdinaryNormalization

namespace UnifiedSievePilot

open Finset Real
open scoped Classical

noncomputable section

def ordinaryPilotPruningBases : Finset ℕ := (range 80).filter Nat.Prime

theorem ordinaryPilotPruningBases_prime : ∀ p ∈ ordinaryPilotPruningBases, p.Prime :=
  fun _ member => (mem_filter.mp member).2

theorem ordinaryPilotPruningBases_card : ordinaryPilotPruningBases.card = 22 := by
  decide +kernel

theorem ordinaryPilotPruningBases_small {N : ℕ} (left : (4643 / 100 : ℝ) ≤ log (N : ℝ)) :
    (ordinaryPilotPruningBases.card : ℝ) ≤ sqrt (N : ℝ) := by
  have positive : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at left)
  have sqrtExp : sqrt (N : ℝ) = exp (log (N : ℝ) / 2) := by
    rw [← log_sqrt (Nat.cast_nonneg N), exp_log (sqrt_pos.mpr (Nat.cast_pos.mpr positive))]
  have expBase : (2 : ℝ) ≤ exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
  rw [ordinaryPilotPruningBases_card, sqrtExp]
  calc
    _ ≤ (2 : ℝ)^5 := by norm_num
    _ ≤ (exp 1)^5 := pow_le_pow_left₀ (by norm_num) expBase 5
    _ ≤ _ := by
      rw [← exp_nat_mul]
      apply exp_le_exp.mpr
      linarith only [left]

theorem ordinaryPilot_tailSubset_bases {length : ℝ} (left : (4643 / 100 : ℝ) ≤ length)
    (right : length ≤ 4667 / 100) :
    ordinaryPrimePrefix ⌊exp ((3 / 32) * length)⌋₊ ⊆ ordinaryPilotPruningBases := by
  intro p member
  have cutoff := (ordinaryPilot_primeCutoff left right).2
  have floor : ⌊exp ((3 / 32) * length)⌋₊ < 80 :=
    (Nat.floor_lt (exp_pos _).le).mpr (by exact_mod_cast cutoff)
  obtain ⟨inside, _, prime⟩ := mem_filter.mp member
  exact mem_filter.mpr ⟨mem_range.mpr ((Nat.le_of_lt_succ (mem_range.mp inside)).trans_lt floor), prime⟩

private theorem prime_le_seven_classification {p : ℕ} (prime : p.Prime) (small : p ≤ 7) :
    p = 2 ∨ p ∈ ordinaryHeadPrimes := by
  interval_cases p <;> norm_num [ordinaryHeadPrimes, Nat.prime_def_lt] at *

/-- The physical exact head is the active part of 3, 5 and 7. Parity
and the true coprimality filter dispose of 2 and the primes dividing N. -/
theorem ordinaryPhysicalHead_iff_active {N n : ℕ} (even : Even N)
    (below : n < N) (coprime : n.Coprime N) :
    (∀ p ∈ (N-n).primeFactors, p ≤ 7 → False) ↔
      ∀ p ∈ ordinaryHeadPrimes, ¬p ∣ N → ¬p ∣ N - n := by
  have noRamified {p : ℕ} (prime : p.Prime) (pDvd : p ∣ N) : ¬ p ∣ N-n := by
    intro hit
    have nDvd : p ∣ n := by
      rw [← Nat.sub_sub_self below.le]
      exact Nat.dvd_sub pDvd hit
    have gcd := Nat.dvd_gcd nDvd pDvd
    rw [coprime.gcd_eq_one] at gcd
    exact prime.not_dvd_one gcd
  constructor
  · intro physical p member _ hit
    have prime : p.Prime := by
      simp only [ordinaryHeadPrimes, mem_insert, mem_singleton] at member
      rcases member with rfl | rfl | rfl <;> decide
    have small : p ≤ 7 := by
      simp only [ordinaryHeadPrimes, mem_insert, mem_singleton] at member
      omega
    exact physical p (Nat.mem_primeFactors.mpr ⟨prime, hit, (Nat.sub_pos_of_lt below).ne'⟩) small
  · intro active p positive small
    obtain ⟨prime, divides, _⟩ := Nat.mem_primeFactors.mp positive
    rcases prime_le_seven_classification prime small with rfl | head
    · exact noRamified prime (even_iff_two_dvd.mp even) divides
    · by_cases ramified : p ∣ N
      · exact noRamified prime ramified divides
      · exact active p head ramified divides

def ordinaryPrunedSievedColumn (N modulus : ℕ) (bases : Finset ℕ) : ℝ :=
  ∑ n ∈ ((ordinaryMangoldtInputs N).filter (fun n => ∀ p ∈ bases, ¬p ∣ n)).filter
    (fun n => modulus ∣ N-n), ordinaryMangoldtWeight N n

def ordinaryPrunedMarkIndices (N : ℕ) : Finset ℕ :=
  (range (N+1)).filter fun q =>
    q.Prime ∧ exp ((3 / 32) * log (N : ℝ)) < (q : ℝ) ∧
      (q : ℝ) ≤ exp ((65 / 192) * log (N : ℝ))

theorem ordinaryPrunedSievedColumn_zero_of_dvd {N q : ℕ}
    (prime : q.Prime) (divides : q ∣ N) (bases : Finset ℕ) :
    ordinaryPrunedSievedColumn N q bases = 0 := by
  unfold ordinaryPrunedSievedColumn
  apply sum_eq_zero
  intro n member
  obtain ⟨inputs, marked⟩ := mem_filter.mp member
  obtain ⟨raw, _⟩ := mem_filter.mp inputs
  obtain ⟨inside, coprime, _⟩ := mem_filter.mp raw
  have dividesInput : q ∣ n := by
    rw [← Nat.sub_sub_self (mem_range.mp inside).le]
    exact Nat.dvd_sub divides marked
  have dividesGcd := Nat.dvd_gcd dividesInput divides
  rw [coprime.gcd_eq_one] at dividesGcd
  exact False.elim (prime.not_dvd_one dividesGcd)

private theorem ordinaryPhysicalMark_eq_zero_above {length : ℝ} (positive : 0 < length) {p : ℕ}
    (above : exp ((65 / 192) * length) < (p : ℝ)) :
    centralOrdinaryComplementMark length p = 0 := by
  have pPositive : (0 : ℝ) < p := (exp_pos _).trans above
  have position : (65 / 192 : ℝ) ≤ log (p : ℝ) / length := by
    exact (le_div_iff₀ positive).mpr ((le_log_iff_exp_le pPositive).mpr above.le)
  have slope : (1 : ℝ) ≤ (log (p : ℝ) / length - 31 / 96) / (65 / 192 - 31 / 96) := by
    exact (le_div_iff₀ (by norm_num)).mpr (by linarith only [position])
  have rampOne : longColumnLowerRamp (31 / 96) (65 / 192) (log (p : ℝ) / length) = 1 := by
    unfold longColumnLowerRamp
    rw [max_eq_right (zero_le_one.trans slope), min_eq_left slope]
  have strictCutoff : exp ((3 / 32) * length) < (p : ℝ) :=
    (exp_le_exp.mpr (by linarith only [positive])).trans_lt above
  simp [centralOrdinaryComplementMark, rampOne, strictCutoff.not_ge]

/-- The analytic preterminal score is exactly one root column minus the
physical marked columns, after removing the same input chains. -/
theorem ordinaryPrunedMangoldtScore_eq_sieved_columns {N : ℕ}
    (lengthPositive : 0 < log (N : ℝ)) (bases : Finset ℕ) :
    ordinaryPrunedMangoldtScore N bases = ordinaryPrunedSievedColumn N 1 bases -
      ∑ q ∈ ordinaryPrunedMarkIndices N,
        centralOrdinaryComplementMark (log (N : ℝ)) q * ordinaryPrunedSievedColumn N q bases := by
  let inputs := (ordinaryMangoldtInputs N).filter (fun n => ∀ p ∈ bases, ¬p ∣ n)
  let marks := ordinaryPrunedMarkIndices N
  let charge := centralOrdinaryComplementMark (log (N : ℝ))
  unfold ordinaryPrunedMangoldtScore ordinaryPrunedSievedColumn
  change (∑ n ∈ inputs, ordinaryMangoldtWeight N n * ordinaryRootMinusMarks N n) =
    (∑ n ∈ inputs.filter (fun n => 1 ∣ N-n), ordinaryMangoldtWeight N n) -
      ∑ q ∈ marks, charge q * ∑ n ∈ inputs.filter (fun n => q ∣ N-n), ordinaryMangoldtWeight N n
  simp_rw [sum_filter, one_dvd, ite_true, mul_sum]
  rw [sum_comm (s := marks)]
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro n member
  have inRaw := (mem_filter.mp member).1
  have below := mem_range.mp (mem_filter.mp inRaw).1
  have complement := Nat.sub_pos_of_lt below
  have survives := (mem_filter.mp inRaw).2.2
  have markSet : marks.filter (· ∣ N-n) = (N-n).primeFactors.filter
      (fun q : ℕ => (q : ℝ) ≤ exp ((65 / 192) * log (N : ℝ))) := by
    ext q
    simp only [marks, ordinaryPrunedMarkIndices, mem_filter, mem_range, Nat.mem_primeFactors]
    constructor
    · rintro ⟨⟨_, prime, _, gate⟩, divides⟩
      exact ⟨⟨prime, divides, complement.ne'⟩, gate⟩
    · rintro ⟨⟨prime, divides, _⟩, gate⟩
      have after := survives q (Nat.mem_primeFactors.mpr ⟨prime, divides, complement.ne'⟩)
      have below := Nat.lt_succ_of_le ((Nat.le_of_dvd complement divides).trans (Nat.sub_le N n))
      exact ⟨⟨below, prime, after, gate⟩, divides⟩
  have localCharge :
      (∑ q ∈ marks, charge q * (if q ∣ N - n then ordinaryMangoldtWeight N n else 0)) =
        ordinaryMangoldtWeight N n * ∑ q ∈ (N-n).primeFactors, charge q := by
    simp only [mul_ite, mul_zero, ← sum_filter]
    rw [markSet, ← sum_mul, mul_comm]
    apply congrArg (fun a : ℝ => ordinaryMangoldtWeight N n * a)
    apply sum_subset (filter_subset _ _)
    intro q factors outside
    exact ordinaryPhysicalMark_eq_zero_above lengthPositive
      (lt_of_not_ge fun h => outside (mem_filter.mpr ⟨factors, h⟩))
  rw [localCharge, ordinaryRootMinusMarks]
  ring

def ordinaryPrunedLowMarkIndices (N : ℕ) : Finset ℕ :=
  (ordinaryPrunedMarkIndices N).filter (fun q : ℕ => (q : ℝ) ≤ exp ((21 / 80) * log (N : ℝ)))

def ordinaryPrunedHighMarkIndices (N : ℕ) : Finset ℕ :=
  (ordinaryPrunedMarkIndices N).filter (fun q : ℕ => ¬(q : ℝ) ≤ exp ((21 / 80) * log (N : ℝ)))

private theorem ordinaryPruned_split_markWeights {N q : ℕ} (member : q ∈ ordinaryPrunedMarkIndices N) :
    centralOrdinaryComplementMark (log (N : ℝ)) q =
      (1 - revisedUpperLongWeight (log (N : ℝ)) q) / 2 := by
  have above := (mem_filter.mp member).2.2.1
  simp [centralOrdinaryComplementMark, revisedUpperLongWeight, above.not_ge]

/-- At the low split every actual mark is exactly one-half. The high
part retains the manuscript's ramp for each individual prime. -/
theorem ordinaryPrunedMangoldtScore_eq_low_high_columns {N : ℕ}
    (lengthPositive : 0 < log (N : ℝ)) (bases : Finset ℕ) :
    ordinaryPrunedMangoldtScore N bases = ordinaryPrunedSievedColumn N 1 bases -
      (∑ q ∈ ordinaryPrunedLowMarkIndices N, ordinaryPrunedSievedColumn N q bases) / 2 -
      (∑ q ∈ ordinaryPrunedHighMarkIndices N,
        (1 - revisedUpperLongWeight (log (N : ℝ)) q) * ordinaryPrunedSievedColumn N q bases) / 2 := by
  rw [ordinaryPrunedMangoldtScore_eq_sieved_columns lengthPositive bases]
  have splitting := sum_filter_add_sum_filter_not (ordinaryPrunedMarkIndices N)
    (fun q : ℕ => (q : ℝ) ≤ exp ((21 / 80) * log (N : ℝ)))
    (fun q => centralOrdinaryComplementMark (log (N : ℝ)) q * ordinaryPrunedSievedColumn N q bases)
  rw [← splitting]
  change ordinaryPrunedSievedColumn N 1 bases -
      ((∑ q ∈ ordinaryPrunedLowMarkIndices N,
        centralOrdinaryComplementMark (log (N : ℝ)) q * ordinaryPrunedSievedColumn N q bases) +
       (∑ q ∈ ordinaryPrunedHighMarkIndices N,
        centralOrdinaryComplementMark (log (N : ℝ)) q * ordinaryPrunedSievedColumn N q bases)) = _
  have first :
      (∑ q ∈ ordinaryPrunedLowMarkIndices N,
        centralOrdinaryComplementMark (log (N : ℝ)) q * ordinaryPrunedSievedColumn N q bases) =
      (∑ q ∈ ordinaryPrunedLowMarkIndices N, ordinaryPrunedSievedColumn N q bases) / 2 := by
    rw [sum_div]
    apply sum_congr rfl
    intro q member
    obtain ⟨original, low⟩ := mem_filter.mp member
    have prime := (mem_filter.mp original).2.1
    have below := low.trans (exp_le_exp.mpr (by linarith only [lengthPositive] :
      (21 / 80) * log (N : ℝ) ≤ (31 / 96) * log (N : ℝ)))
    rw [ordinaryPruned_split_markWeights original,
      revisedUpperLongWeight_eq_zero lengthPositive prime.pos below]
    ring
  have second :
      (∑ q ∈ ordinaryPrunedHighMarkIndices N,
        centralOrdinaryComplementMark (log (N : ℝ)) q * ordinaryPrunedSievedColumn N q bases) =
      (∑ q ∈ ordinaryPrunedHighMarkIndices N,
        (1 - revisedUpperLongWeight (log (N : ℝ)) q) * ordinaryPrunedSievedColumn N q bases) / 2 := by
    rw [sum_div]
    exact sum_congr rfl (fun q member => by
      rw [ordinaryPruned_split_markWeights (mem_filter.mp member).1]
      ring)
  rw [first, second]
  ring

#print axioms ordinaryPrunedMangoldtScore_eq_sieved_columns
#print axioms ordinaryPrunedMangoldtScore_eq_low_high_columns
#print axioms ordinaryPrunedSievedColumn_zero_of_dvd
#print axioms ordinaryPhysicalHead_iff_active
#print axioms ordinaryPilotPruningBases_small

end
end UnifiedSievePilot
