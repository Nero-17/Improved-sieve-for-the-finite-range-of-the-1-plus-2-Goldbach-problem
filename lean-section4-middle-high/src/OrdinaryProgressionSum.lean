import OrdinaryPhysicalWordSum
import OrdinaryScoreProjection

namespace UnifiedSievePilot

open Finset MeasureTheory Set
open scoped Classical

noncomputable section

def ordinaryWordProbability (coordinates : Finset ℕ) (parity : OrdinaryParity)
    (length level : ℝ) (word : List ℕ) : ℝ :=
  (uniformLabelDraws coordinates).real
    {sample | ordinaryRosserPasses parity
      (fun p => ordinaryPhysicalLabel length (sieveSample coordinates sample) p / length)
      (level / length) word}

private theorem actualWordIndicator {length : ℝ} {word : List ℕ}
    (support : word ∈ ordinaryPhysicalDivisors length) (complement : ℕ) :
    (word.map (primeDivisibility complement)).prod =
      if word.prod ∣ complement then (1 : ℝ) else 0 := by
  have distinct : word.Nodup := by
    unfold ordinaryPhysicalDivisors at support
    obtain ⟨subset, _, rfl⟩ := mem_image.mp support
    exact Finset.sort_nodup subset (· ≥ ·)
  have allPrime (p : ℕ) (member : p ∈ word) : p.Prime :=
    (ordinaryPhysicalDivisors_prime support member).2
  have indicators (words : List ℕ) :
      (words.map (primeDivisibility complement)).prod =
        if ∀ p ∈ words, p ∣ complement then (1 : ℝ) else 0 := by
    induction words with
    | nil => simp
    | cons p ps ih =>
      simp only [List.map_cons, List.prod_cons, ih]
      by_cases head : p ∣ complement <;> by_cases tail : ∀ q ∈ ps, q ∣ complement <;>
        simp only [primeDivisibility, List.forall_mem_cons, head, tail, ite_true, ite_false,
          true_and, false_and, zero_mul, one_mul]
  rw [indicators]
  by_cases divides : word.prod ∣ complement
  · rw [ite_eq_left divides, ite_eq_left ((physicalWord_primeProduct_divides distinct allPrime).mp divides)]
  · rw [ite_eq_right divides, ite_eq_right (fun allUnit =>
      divides ((physicalWord_primeProduct_divides distinct allPrime).mpr allUnit))]

def ordinaryWordSign (word : List ℕ) : ℝ :=
  if word.length % 2 = 0 then 1 else -1

theorem ordinaryAveragedRosser_eq_progressionCoefficients (coordinates : Finset ℕ) (parity : OrdinaryParity)
    {length level : ℝ} (positive : 0 < length) (complement : ℕ) :
    let primes := ordinaryPrimePrefix ⌊Real.exp ((3 / 32 : ℝ) * length)⌋₊
    let masses := averagedRosserBounds coordinates length level (primes.sort (· ≥ ·)) complement
    (match parity with
      | .lower => masses.1
      | .upper => masses.2) =
      ∑ word ∈ ordinaryPhysicalDivisors length,
        ordinaryWordProbability coordinates parity length level word * ordinaryWordSign word *
          (if word.prod ∣ complement then (1 : ℝ) else 0) := by
  intro primes masses
  let μ := uniformLabelDraws coordinates
  let value (word : List ℕ) := (word.map (primeDivisibility complement)).prod
  let signed (word : List ℕ) := ordinaryWordSign word * value word
  let pointValue (sample : ↥coordinates → ℝ) :=
    ordinaryRosserSum (ordinaryPhysicalDivisors length) value
      (ordinaryRosserPasses parity (fun p => ordinaryPhysicalLabel length (sieveSample coordinates sample) p / length)
        (level / length))
  have average :
      (match parity with
        | .lower => masses.1
        | .upper => masses.2) = ∫ sample, pointValue sample ∂μ := by
    have pointwise (sample : ↥coordinates → ℝ) :=
      ordinaryRosserMass_eq_physicalWordSum parity (level := level) positive
        (sieveSample coordinates sample) (primeDivisibility complement)
    cases parity
    · exact integral_congr_ae (ae_of_all _ fun sample => (pointwise sample))
    · exact integral_congr_ae (ae_of_all _ fun sample => (pointwise sample))
  calc
    _ = ∫ sample, pointValue sample ∂μ := average
    _ = ∑ word ∈ ordinaryPhysicalDivisors length,
        ordinaryWordProbability coordinates parity length level word * signed word := by
      have result :=
        (ordinaryWeightedAcceptance_integral coordinates parity length (level / length)
          (ordinaryPhysicalDivisors length) id signed).2
      convert result using 2
      · funext sample
        unfold pointValue ordinaryRosserSum
        apply sum_congr rfl
        intro word _
        simp only [Set.indicator_apply, Set.mem_ofPred_eq, id_eq, signed, ordinaryWordSign]
        split_ifs <;> ring
      · rfl
    _ = _ := by
      apply sum_congr rfl
      intro word member
      unfold signed value
      rw [actualWordIndicator member, mul_assoc]

#print axioms ordinaryAveragedRosser_eq_progressionCoefficients

/-- Changing the order of the two finite sums leaves the exact progression
at each squarefree divisor. The weight and the actual head can be chosen
before expanding the ordinary branch. -/
theorem ordinaryWeightedRosser_eq_columns (N : ℕ) (coordinates inputs : Finset ℕ)
    (parity : OrdinaryParity) {length level : ℝ} (positive : 0 < length) (weight : ℕ → ℝ) :
    let primes := ordinaryPrimePrefix ⌊Real.exp ((3 / 32 : ℝ) * length)⌋₊
    let coefficient := fun word =>
      ordinaryWordProbability coordinates parity length level word * ordinaryWordSign word
    (∑ n ∈ inputs, weight n *
      (match parity with
        | .lower => (averagedRosserBounds coordinates length level (primes.sort (· ≥ ·)) (N - n)).1
        | .upper => (averagedRosserBounds coordinates length level (primes.sort (· ≥ ·)) (N - n)).2)) =
      ∑ word ∈ ordinaryPhysicalDivisors length,
        coefficient word * ∑ n ∈ inputs.filter (fun n => word.prod ∣ N - n), weight n := by
  intro primes coefficient
  have values (n : ℕ) :
      (match parity with
        | .lower => (averagedRosserBounds coordinates length level (primes.sort (· ≥ ·)) (N - n)).1
        | .upper => (averagedRosserBounds coordinates length level (primes.sort (· ≥ ·)) (N - n)).2) =
        ∑ word ∈ ordinaryPhysicalDivisors length, coefficient word *
          (if word.prod ∣ N - n then (1 : ℝ) else 0) :=
    ordinaryAveragedRosser_eq_progressionCoefficients coordinates parity positive (N - n)
  simp_rw [values, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro word _
  rw [sum_filter]
  apply sum_congr rfl
  intro n _
  by_cases divides : word.prod ∣ N - n <;> simp [divides] <;> ring

#print axioms ordinaryWeightedRosser_eq_columns

end

end UnifiedSievePilot
