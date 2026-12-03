import OrdinaryPrunedHighSquare

namespace UnifiedSievePilot

open Finset Real
open scoped Classical

noncomputable section

def ordinarySquareNoHitProbability (omitted : Finset ℕ) : ℝ :=
  ∏ p ∈ omitted, ((p : ℝ) - 2) / ((p : ℝ) - 1)

private theorem ordinarySquareNoHitFactor_bounds {p : ℕ} (above : 2 < p) :
    0 < ((p : ℝ) - 2) / ((p : ℝ) - 1) ∧ ((p : ℝ) - 2) / ((p : ℝ) - 1) ≤ 1 := by
  have realAbove : (2 : ℝ) < p := by exact_mod_cast above
  have positive : 0 < (p : ℝ) - 1 := by linarith only [realAbove]
  exact ⟨div_pos (sub_pos.mpr realAbove) positive,
    (div_le_one positive).mpr (by linarith)⟩

theorem ordinarySquareNoHitProbability_pos {omitted : Finset ℕ}
    (above : ∀ p ∈ omitted, 2 < p) : 0 < ordinarySquareNoHitProbability omitted :=
  prod_pos fun p member => (ordinarySquareNoHitFactor_bounds (above p member)).1

private theorem ordinarySquareNoHitFactor_mul_sq_le {p : ℕ} (above : 2 < p) (base weight : ℝ) :
    (((p : ℝ) - 2) / ((p : ℝ) - 1)) * (base + weight) ^ 2 ≤
      base ^ 2 + ((p : ℝ) - 2) * weight ^ 2 := by
  have realAbove : (2 : ℝ) < p := by exact_mod_cast above
  have positive : 0 < (p : ℝ) - 1 := by linarith only [realAbove]
  rw [div_mul_eq_mul_div, div_le_iff₀ positive]
  nlinarith only [sq_nonneg (base - ((p : ℝ) - 2) * weight)]

/-- The all-no-hit outcome contributes to the quadratic average with its
product probability. Centered virtual hits have variance `p - 2`. -/
theorem ordinarySquareNoHitProbability_mul_sq_le (omitted : Finset ℕ)
    (above : ∀ p ∈ omitted, 2 < p) (weight : ℕ → ℝ) (base : ℝ) :
    ordinarySquareNoHitProbability omitted * (base + ∑ p ∈ omitted, weight p) ^ 2 ≤
      base ^ 2 + ∑ p ∈ omitted, ((p : ℝ) - 2) * weight p ^ 2 := by
  induction omitted using Finset.induction_on generalizing base with
  | empty => simp [ordinarySquareNoHitProbability]
  | @insert p omitted fresh ih =>
    have primeAbove := above p (mem_insert_self _ _)
    have tailAbove : ∀ q ∈ omitted, 2 < q := fun q member => above q (mem_insert_of_mem member)
    have varianceNonnegative : 0 ≤ ∑ q ∈ omitted, ((q : ℝ) - 2) * weight q ^ 2 := by
      apply sum_nonneg
      intro q member
      have realAbove : (2 : ℝ) < q := by exact_mod_cast tailAbove q member
      exact mul_nonneg (sub_pos.mpr realAbove).le (sq_nonneg _)
    have factor := ordinarySquareNoHitFactor_bounds primeAbove
    simp only [ordinarySquareNoHitProbability, prod_insert fresh, sum_insert fresh]
    rw [mul_assoc, show base + (weight p + ∑ q ∈ omitted, weight q) =
      (base + weight p) + ∑ q ∈ omitted, weight q by ring]
    calc
      _ ≤ (((p : ℝ) - 2) / ((p : ℝ) - 1)) *
          ((base + weight p) ^ 2 + ∑ q ∈ omitted, ((q : ℝ) - 2) * weight q ^ 2) :=
        mul_le_mul_of_nonneg_left (ih tailAbove (base + weight p)) factor.1.le
      _ ≤ _ := by
        rw [mul_add]
        have scalar := ordinarySquareNoHitFactor_mul_sq_le primeAbove base (weight p)
        have variance := mul_le_of_le_one_left varianceNonnegative factor.2
        linarith only [scalar, variance]

/-- The averaged square keeps the normalization of the original full support. -/
def ordinaryMarkedVirtualSquare (primes omitted : Finset ℕ) (radius : ℝ) (hit : ℕ → Prop) : ℝ :=
  (((1 - 1 / radius) + ∑ p ∈ primes \ omitted,
        ordinarySquarePrimeWeight radius p * ordinaryCentered p (hit p)) ^ 2 +
      ∑ p ∈ omitted, ((p : ℝ) - 2) * ordinarySquarePrimeWeight radius p ^ 2) /
    ((1 - 1 / radius) + ∑ p ∈ primes, ordinarySquarePrimeWeight radius p) ^ 2

/-- Removing an impossible hit changes only the centered terms and incurs the
inverse all-no-hit probability. The normalization still uses every generator. -/
theorem ordinaryMarkedSquare_le_virtual {primes omitted : Finset ℕ} {radius : ℝ}
    (included : omitted ⊆ primes) (radiusLarge : 1 < radius)
    (within : ∀ p ∈ primes, 2 < p ∧ (p : ℝ) ≤ radius)
    (hit : ℕ → Prop) (avoids : ∀ p ∈ omitted, ¬hit p) :
    ordinaryMarkedSquare primes radius hit ≤
      ordinaryMarkedVirtualSquare primes omitted radius hit / ordinarySquareNoHitProbability omitted := by
  have above (p : ℕ) (member : p ∈ omitted) := (within p (included member)).1
  have probabilityPositive := ordinarySquareNoHitProbability_pos above
  have normalizationPositive := ordinaryMarkedSquare_normalizer_pos primes radiusLarge within
  let weight (p : ℕ) := ordinarySquarePrimeWeight radius p
  let centered (p : ℕ) := weight p * ordinaryCentered p (hit p)
  have split : (∑ p ∈ primes \ omitted, centered p) + (∑ p ∈ omitted, weight p) =
      ∑ p ∈ primes, centered p := by
    have omittedSum : (∑ p ∈ omitted, centered p) = ∑ p ∈ omitted, weight p := by
      apply sum_congr rfl
      intro p member
      simp [centered, ordinaryCentered, avoids p member]
    rw [← omittedSum, sum_sdiff included]
  have average := ordinarySquareNoHitProbability_mul_sq_le omitted above weight
    ((1 - 1 / radius) + ∑ p ∈ primes \ omitted, centered p)
  rw [add_assoc, split] at average
  unfold ordinaryMarkedSquare ordinaryMarkedSquareNumerator ordinaryMarkedVirtualSquare
  apply (le_div_iff₀ probabilityPositive).mpr
  rw [mul_comm, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right average normalizationPositive.le

def ordinaryHighSquareOmittedPrimes (N mark : ℕ) : Finset ℕ :=
  (ordinaryActualHighSquarePrimes (log (N : ℝ)) mark).filter (fun p => p ∣ N)

def ordinaryPrunedHighVirtualSquareColumn (N mark : ℕ) (bases : Finset ℕ) : ℝ :=
  ∑ n ∈ ordinaryPrunedHighHeadInputs N mark bases,
    ordinaryMangoldtWeight N n *
      ordinaryMarkedVirtualSquare (ordinaryActualHighSquarePrimes (log (N : ℝ)) mark)
        (ordinaryHighSquareOmittedPrimes N mark) (ordinaryMarkedSquareRadius (log (N : ℝ)) mark)
        (fun p => p ∣ N - n)

theorem ordinaryPrunedSievedColumn_le_virtualHighSquare {N mark : ℕ}
    (left : (4643 / 100 : ℝ) ≤ log (N : ℝ)) (right : log (N : ℝ) ≤ 4667 / 100)
    (markPositive : 0 < mark) (markUpper : (mark : ℝ) ≤ exp ((65 / 192) * log (N : ℝ)))
    (bases : Finset ℕ) :
    ordinaryPrunedSievedColumn N mark bases ≤ ordinaryPrunedHighVirtualSquareColumn N mark bases /
      ordinarySquareNoHitProbability (ordinaryHighSquareOmittedPrimes N mark) := by
  apply (ordinaryPrunedSievedColumn_le_highSquare left right markPositive markUpper bases).trans
  unfold ordinaryPrunedHighSquareColumn ordinaryPrunedHighSquareColumnOn ordinaryPrunedHighVirtualSquareColumn
  rw [div_eq_mul_inv, sum_mul]
  apply sum_le_sum
  intro n member
  rw [mul_assoc, ← div_eq_mul_inv]
  have input := mem_filter.mp member
  apply mul_le_mul_of_nonneg_left _ (ordinaryMangoldtWeight_nonneg (mem_range.mp input.1))
  have radiusLarge := ordinaryPilot_highSquareRadius_gt_one left right markPositive markUpper
  apply ordinaryMarkedSquare_le_virtual (filter_subset _ _) radiusLarge
  · intro p pMember
    obtain ⟨below, _, above, _⟩ := mem_filter.mp pMember
    exact ⟨(by decide : 2 < 5).trans above,
      (Nat.le_floor_iff (zero_lt_one.trans radiusLarge).le).mp (Nat.le_of_lt_succ (mem_range.mp below))⟩
  · intro p pMember hit
    obtain ⟨pTrue, divides⟩ := mem_filter.mp pMember
    have prime := (mem_filter.mp pTrue).2.1
    have dividesPrime : p ∣ n := by
      rw [← Nat.sub_sub_self (mem_range.mp input.1).le]
      exact Nat.dvd_sub divides hit
    have dividesGcd := Nat.dvd_gcd dividesPrime divides
    rw [input.2.1.gcd_eq_one] at dividesGcd
    exact prime.not_dvd_one dividesGcd

def ordinaryPrunedHighVirtualSquarePayment (N : ℕ) (bases : Finset ℕ) : ℝ :=
  (∑ q ∈ ordinaryPrunedHighMarkIndices N,
    (1 - revisedUpperLongWeight (log (N : ℝ)) q) *
      (ordinaryPrunedHighVirtualSquareColumn N q bases /
        ordinarySquareNoHitProbability (ordinaryHighSquareOmittedPrimes N q))) / 2

theorem ordinaryPrunedHighMarkPayment_le_virtualHighSquares {N : ℕ}
    (left : (4643 / 100 : ℝ) ≤ log (N : ℝ)) (right : log (N : ℝ) ≤ 4667 / 100)
    (bases : Finset ℕ) :
    ordinaryPrunedHighMarkPayment N bases ≤ ordinaryPrunedHighVirtualSquarePayment N bases := by
  unfold ordinaryPrunedHighMarkPayment ordinaryPrunedHighVirtualSquarePayment
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply sum_le_sum
  intro q member
  have marks := (mem_filter.mp (mem_filter.mp member).1).2
  exact mul_le_mul_of_nonneg_left
    (ordinaryPrunedSievedColumn_le_virtualHighSquare left right marks.1.pos marks.2.2 bases)
    (sub_nonneg.mpr (revisedUpperLongWeight_le_one (log (N : ℝ)) q))

#print axioms ordinarySquareNoHitProbability_mul_sq_le
#print axioms ordinaryMarkedSquare_le_virtual
#print axioms ordinaryPrunedSievedColumn_le_virtualHighSquare
#print axioms ordinaryPrunedHighMarkPayment_le_virtualHighSquares

end
end UnifiedSievePilot
