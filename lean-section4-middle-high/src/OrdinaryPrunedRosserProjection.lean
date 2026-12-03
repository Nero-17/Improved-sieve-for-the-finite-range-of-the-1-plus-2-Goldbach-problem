import OrdinaryProgressionSum
import OrdinaryTerminalPrunedColumns

namespace UnifiedSievePilot

open Finset Real
open scoped Classical

noncomputable section

def ordinaryPrunedHeadProgressionInputs (N mark : ℕ) (bases : Finset ℕ) : Finset ℕ :=
  (range N).filter fun n => n.Coprime N ∧ (∀ p ∈ bases, ¬p ∣ n) ∧ mark ∣ N - n ∧
    ∀ q ∈ (N-n).primeFactors, q ≤ 7 → False

def ordinaryPrunedHeadColumn (N mark divisor : ℕ) (bases : Finset ℕ) : ℝ :=
  ∑ n ∈ (ordinaryPrunedHeadProgressionInputs N mark bases).filter (fun n => divisor ∣ N - n),
    ordinaryMangoldtWeight N n

theorem ordinaryPrunedHeadColumn_eq_active_head {N : ℕ} (even : Even N)
    (mark divisor : ℕ) (bases : Finset ℕ) :
    ordinaryPrunedHeadColumn N mark divisor bases =
      ∑ n ∈ (range N).filter (fun n => n.Coprime N ∧ (∀ p ∈ bases, ¬p ∣ n) ∧
        mark ∣ N - n ∧ divisor ∣ N - n ∧ ∀ p ∈ ordinaryHeadPrimes, ¬p ∣ N → ¬p ∣ N - n),
        ordinaryMangoldtWeight N n := by
  unfold ordinaryPrunedHeadColumn ordinaryPrunedHeadProgressionInputs
  apply sum_congr _ (fun _ _ => rfl)
  ext n
  simp only [mem_filter]
  constructor
  · rintro ⟨⟨inRange, coprime, retained, marked, physical⟩, supported⟩
    exact ⟨inRange, coprime, retained, marked, supported,
      (ordinaryPhysicalHead_iff_active even (mem_range.mp inRange) coprime).mp physical⟩
  · rintro ⟨inRange, coprime, retained, marked, supported, active⟩
    exact ⟨⟨inRange, coprime, retained, marked,
      (ordinaryPhysicalHead_iff_active even (mem_range.mp inRange) coprime).mpr active⟩, supported⟩

def ordinaryPrunedRosserProgressionForm (N mark : ℕ) (bases coordinates : Finset ℕ)
    (parity : OrdinaryParity) (level : ℝ) : ℝ :=
  ∑ word ∈ ordinaryPhysicalDivisors (log (N : ℝ)),
    ordinaryWordProbability coordinates parity (log (N : ℝ)) level word *
      ordinaryWordSign word * ordinaryPrunedHeadColumn N mark word.prod bases

private theorem prunedHead_sift_filter {N mark : ℕ} (headBelow : (7 : ℝ) ≤
    exp ((3 / 32) * log (N : ℝ))) (bases : Finset ℕ) :
    let primes := ordinaryPrimePrefix ⌊exp ((3 / 32) * log (N : ℝ))⌋₊
    ((ordinaryMangoldtInputs N).filter (fun n => ∀ p ∈ bases, ¬p ∣ n)).filter
        (fun n => mark ∣ N-n) =
      (ordinaryPrunedHeadProgressionInputs N mark bases).filter
        (fun n => ∀ p ∈ primes, ¬p ∣ N - n) := by
  intro primes
  ext n
  simp only [ordinaryMangoldtInputs, ordinaryPrunedHeadProgressionInputs, mem_filter]
  constructor
  · rintro ⟨⟨⟨below, coprime, sifted⟩, pruned⟩, marked⟩
    have complement := Nat.sub_pos_of_lt (mem_range.mp below)
    refine ⟨⟨below, coprime, pruned, marked, ?_⟩, ?_⟩
    · intro p member pBelow
      have fence : (p : ℝ) ≤ 7 := by exact_mod_cast pBelow
      exact (not_lt_of_ge (fence.trans headBelow)) (sifted p member)
    · intro p member divides
      have checked := mem_filter.mp member
      have belowFloor := Nat.le_of_lt_succ (mem_range.mp checked.1)
      have fence := (Nat.le_floor_iff (exp_pos _).le).mp belowFloor
      have factor : p ∈ (N - n).primeFactors :=
        Nat.mem_primeFactors.mpr ⟨checked.2.2, divides, complement.ne'⟩
      exact (not_lt_of_ge fence) (sifted p factor)
  · rintro ⟨⟨below, coprime, pruned, marked, head⟩, tail⟩
    refine ⟨⟨⟨below, coprime, ?_⟩, pruned⟩, marked⟩
    intro p member
    obtain ⟨prime, divides, _⟩ := Nat.mem_primeFactors.mp member
    by_contra! pBelow
    have pAbove : 7 < p := Nat.lt_of_not_ge (head p member)
    have pFloor := (Nat.le_floor_iff (exp_pos _).le).mpr pBelow
    exact tail p (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le pFloor), pAbove, prime⟩) divides

private theorem ordinaryPrunedRosserProgressionForm_eq_average (N mark : ℕ)
    (bases coordinates : Finset ℕ) (parity : OrdinaryParity) (level : ℝ)
    (lengthPositive : 0 < log (N : ℝ)) :
    let primes := ordinaryPrimePrefix ⌊exp ((3 / 32) * log (N : ℝ))⌋₊
    ordinaryPrunedRosserProgressionForm N mark bases coordinates parity level =
      ∑ n ∈ ordinaryPrunedHeadProgressionInputs N mark bases, ordinaryMangoldtWeight N n *
        (match parity with
        | .lower => (averagedRosserBounds coordinates (log (N : ℝ)) level (primes.sort (· ≥ ·)) (N - n)).1
        | .upper => (averagedRosserBounds coordinates (log (N : ℝ)) level (primes.sort (· ≥ ·)) (N - n)).2) := by
  intro primes
  exact (ordinaryWeightedRosser_eq_columns N coordinates
    (ordinaryPrunedHeadProgressionInputs N mark bases) parity (level := level)
    lengthPositive (ordinaryMangoldtWeight N)).symm

/-- Both actually pruned quadratic Mangoldt columns are bounded by the
uniformly sampled, signed progression coefficients. A mark of one gives the root. -/
theorem ordinaryPrunedSievedColumn_rosser_bounds {N : ℕ} (lengthPositive : 0 < log (N : ℝ))
    (headBelow : (7 : ℝ) ≤ exp ((3 / 32) * log (N : ℝ)))
    (mark : ℕ) (bases coordinates : Finset ℕ) (level : ℝ) :
    ordinaryPrunedRosserProgressionForm N mark bases coordinates .lower level ≤
      ordinaryPrunedSievedColumn N mark bases ∧
    ordinaryPrunedSievedColumn N mark bases ≤
      ordinaryPrunedRosserProgressionForm N mark bases coordinates .upper level := by
  let primes := ordinaryPrimePrefix ⌊exp ((3 / 32) * log (N : ℝ))⌋₊
  let head := ordinaryPrunedHeadProgressionInputs N mark bases
  let survives (n : ℕ) := ∀ p ∈ primes, ¬p ∣ N - n
  have physical : ordinaryPrunedSievedColumn N mark bases =
      ∑ n ∈ head, (if survives n then ordinaryMangoldtWeight N n else 0) := by
    unfold ordinaryPrunedSievedColumn
    rw [prunedHead_sift_filter (mark := mark) headBelow bases]
    rw [sum_filter]
  have weights (n : ℕ) (member : n ∈ head) : 0 ≤ ordinaryMangoldtWeight N n :=
    ordinaryMangoldtWeight_nonneg (mem_range.mp (mem_filter.mp member).1)
  have headIdentity (n : ℕ) :
      (if survives n then ordinaryMangoldtWeight N n else 0) =
        ordinaryMangoldtWeight N n * (if ∀ p ∈ primes.sort (· ≥ ·), ¬p ∣ N - n then 1 else 0) := by
    have equivalence : (∀ p ∈ primes.sort (· ≥ ·), ¬p ∣ N - n) ↔ survives n := by simp [survives]
    by_cases yes : survives n
    · rw [ite_eq_left yes, ite_eq_left (equivalence.mpr yes), mul_one]
    · rw [ite_eq_right yes, ite_eq_right (mt equivalence.mp yes), mul_zero]
  constructor
  · rw [ordinaryPrunedRosserProgressionForm_eq_average N mark bases coordinates .lower level lengthPositive, physical]
    apply sum_le_sum
    intro n member
    rw [headIdentity]
    exact mul_le_mul_of_nonneg_left
      (averagedRosser_sandwich coordinates (log (N : ℝ)) level (primes.sort (· ≥ ·)) (N - n)).1 (weights n member)
  · rw [ordinaryPrunedRosserProgressionForm_eq_average N mark bases coordinates .upper level lengthPositive, physical]
    apply sum_le_sum
    intro n member
    rw [headIdentity]
    exact mul_le_mul_of_nonneg_left
      (averagedRosser_sandwich coordinates (log (N : ℝ)) level (primes.sort (· ≥ ·)) (N - n)).2 (weights n member)

def ordinaryPrunedLowRosserPayment (N : ℕ) (bases coordinates : Finset ℕ) : ℝ :=
  (∑ q ∈ ordinaryPrunedLowMarkIndices N,
    ordinaryPrunedRosserProgressionForm N q bases coordinates .upper
      (ordinaryMarkedLevel (log (N : ℝ)) q)) / 2

def ordinaryPrunedHighMarkPayment (N : ℕ) (bases : Finset ℕ) : ℝ :=
  (∑ q ∈ ordinaryPrunedHighMarkIndices N,
    (1 - revisedUpperLongWeight (log (N : ℝ)) q) * ordinaryPrunedSievedColumn N q bases) / 2

/-- True upper low-mark Rosser prices and the original high-mark price
can be combined before restoring the pruned Mangoldt input chains. -/
theorem ordinaryPrunedMangoldtScore_ge_rosserComponents {N : ℕ}
    (lengthPositive : 0 < log (N : ℝ))
    (headBelow : (7 : ℝ) ≤ exp ((3 / 32) * log (N : ℝ)))
    (bases coordinates : Finset ℕ) :
    ordinaryPrunedRosserProgressionForm N 1 bases coordinates .lower
        (ordinaryUnmarkedLevel (log (N : ℝ))) -
      ordinaryPrunedLowRosserPayment N bases coordinates -
      ordinaryPrunedHighMarkPayment N bases ≤ ordinaryPrunedMangoldtScore N bases := by
  rw [ordinaryPrunedMangoldtScore_eq_low_high_columns lengthPositive bases]
  have lower := (ordinaryPrunedSievedColumn_rosser_bounds lengthPositive headBelow 1 bases coordinates
    (ordinaryUnmarkedLevel (log (N : ℝ)))).1
  have upper :
      (∑ q ∈ ordinaryPrunedLowMarkIndices N, ordinaryPrunedSievedColumn N q bases) / 2 ≤
        ordinaryPrunedLowRosserPayment N bases coordinates := by
    unfold ordinaryPrunedLowRosserPayment
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact sum_le_sum fun q _ => (ordinaryPrunedSievedColumn_rosser_bounds lengthPositive headBelow q bases
      coordinates (ordinaryMarkedLevel (log (N : ℝ)) q)).2
  exact sub_le_sub_right (sub_le_sub lower upper) _

#print axioms ordinaryPrunedSievedColumn_rosser_bounds
#print axioms ordinaryPrunedMangoldtScore_ge_rosserComponents
#print axioms ordinaryPrunedHeadColumn_eq_active_head

end
end UnifiedSievePilot
