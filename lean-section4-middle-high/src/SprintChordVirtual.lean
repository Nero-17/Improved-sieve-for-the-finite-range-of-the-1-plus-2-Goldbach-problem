import SprintChordSquare
import OrdinaryVirtualSquare

namespace UnifiedSievePilot

open Finset
open scoped BigOperators Classical

noncomputable section

/-- Independent hit/no-hit averaging on the coordinates where a physical hit
is impossible. The weight of the empty hit set is the all-no-hit probability. -/
def sprintChordVirtualNumerator (radius ceiling : ℝ) (omitted : Finset ℕ) (hit : ℕ → Prop) : ℝ :=
  ∑ mask ∈ omitted.powerset,
    (∏ p ∈ omitted, if p ∈ mask then 1 / ((p : ℝ) - 1) else ((p : ℝ) - 2) / ((p : ℝ) - 1)) *
      sprintChordSquareNumerator radius ceiling (fun p => hit p ∨ p ∈ mask) ^ 2

theorem sprintChordSquare_le_virtual {radius ceiling : ℝ} (omitted : Finset ℕ)
    (aboveTwo : ∀ p ∈ omitted, 2 < p) (hit : ℕ → Prop) :
    (sprintChordSquareNumerator radius ceiling hit / sprintChordSquareNormalizer radius ceiling) ^ 2 ≤
      (sprintChordVirtualNumerator radius ceiling omitted hit / sprintChordSquareNormalizer radius ceiling ^ 2) /
        ordinarySquareNoHitProbability omitted := by
  have measuredPositive := ordinarySquareNoHitProbability_pos aboveTwo
  have emptyWeight : ∅ ∈ omitted.powerset := mem_powerset.mpr (empty_subset _)
  let contribution (mask : Finset ℕ) : ℝ :=
    (∏ p ∈ omitted, if p ∈ mask then 1 / ((p : ℝ) - 1) else ((p : ℝ) - 2) / ((p : ℝ) - 1)) *
      sprintChordSquareNumerator radius ceiling (fun p => hit p ∨ p ∈ mask) ^ 2
  have nonnegative (mask : Finset ℕ) (_ : mask ∈ omitted.powerset) : 0 ≤ contribution mask := by
    unfold contribution
    apply mul_nonneg _ (sq_nonneg _)
    apply Finset.prod_nonneg
    intro p member
    have large : (2 : ℝ) < p := by exact_mod_cast aboveTwo p member
    have denominator : 0 ≤ (p : ℝ) - 1 := by linarith only [large]
    split
    · exact div_nonneg zero_le_one denominator
    · exact div_nonneg (sub_nonneg.mpr large.le) denominator
  have noHit := Finset.single_le_sum (f := contribution) nonnegative emptyWeight
  have emptyNumerator : sprintChordSquareNumerator radius ceiling (fun p => hit p ∨ p ∈ (∅ : Finset ℕ)) =
      sprintChordSquareNumerator radius ceiling hit := by
    congr 1
    funext p
    simp
  have emptyValue : contribution ∅ = ordinarySquareNoHitProbability omitted *
      sprintChordSquareNumerator radius ceiling hit ^ 2 := by
    unfold contribution
    rw [emptyNumerator]
    simp [ordinarySquareNoHitProbability]
  rw [emptyValue] at noHit
  apply (le_div_iff₀ measuredPositive).mpr
  rw [div_pow, div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  rw [mul_comm]
  exact noHit

def sprintChordPrunedVirtualColumn (N mark : ℕ) (bases omitted : Finset ℕ) : ℝ :=
  let length := Real.log (N : ℝ)
  let radius := ordinaryMarkedSquareRadius length mark
  let ceiling := Real.exp ((3 / 32 : ℝ) * length)
  ∑ n ∈ ordinaryPrunedHighHeadInputs N mark bases, ordinaryMangoldtWeight N n *
    (sprintChordVirtualNumerator radius ceiling omitted (fun p => p ∣ N - n) /
      sprintChordSquareNormalizer radius ceiling ^ 2)

/-- The same averaged square majorizes the real marked column for all
squarefree support sizes. The omitted set can be the actual prime factors of N
among the high-square coordinates. -/
theorem sprintChord_prunedColumn_le_virtual {N mark : ℕ} (bases omitted : Finset ℕ)
    (aboveTwo : ∀ p ∈ omitted, 2 < p)
    (headValid : (5 : ℝ) ≤ Real.exp ((3 / 32 : ℝ) * Real.log (N : ℝ)))
    (radiusLarge : 1 < ordinaryMarkedSquareRadius (Real.log (N : ℝ)) mark) :
    ordinaryPrunedSievedColumn N mark bases ≤
      sprintChordPrunedVirtualColumn N mark bases omitted / ordinarySquareNoHitProbability omitted := by
  have positive := sprintChordSquareNormalizer_pos (ceiling := Real.exp ((3 / 32 : ℝ) * Real.log (N : ℝ))) radiusLarge
  apply (sprintChord_prunedColumn_le_square bases headValid positive.ne').trans
  unfold sprintChordPrunedVirtualColumn
  dsimp only
  rw [div_eq_mul_inv _ (ordinarySquareNoHitProbability omitted), Finset.sum_mul]
  apply Finset.sum_le_sum
  intro n hn
  rw [mul_assoc, ← div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_left (sprintChordSquare_le_virtual omitted aboveTwo _) _
  exact ordinaryMangoldtWeight_nonneg (mem_range.mp (mem_filter.mp hn).1)

/-- Missing primes above the exact head are averaged out of the new full
square. The finite set includes every such sieve coordinate up to z. -/
def sprintChordOmittedSquarePrimes (N : ℕ) : Finset ℕ :=
  N.primeFactors.filter fun p => 5 < p ∧
    (p : ℝ) ≤ Real.exp ((3 / 32 : ℝ) * Real.log (N : ℝ))

theorem sprintChord_prunedInput_avoids_omitted {N mark input : ℕ} {bases : Finset ℕ}
    (inputMember : input ∈ ordinaryPrunedHighHeadInputs N mark bases) :
    ∀ p ∈ sprintChordOmittedSquarePrimes N, ¬ p ∣ N - input := by
  have inputInfo := Finset.mem_filter.mp inputMember
  have inputBelow := (Finset.mem_range.mp inputInfo.1).le
  intro p hp hit
  obtain ⟨prime, dividesNumber, _⟩ := Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1
  have dividesInput : p ∣ input := by
    rw [← Nat.sub_sub_self inputBelow]
    exact Nat.dvd_sub dividesNumber hit
  have dividesGcd := Nat.dvd_gcd dividesInput dividesNumber
  rw [inputInfo.2.1.gcd_eq_one] at dividesGcd
  exact prime.not_dvd_one dividesGcd

def sprintChordPrunedHighPayment (N : ℕ) (bases : Finset ℕ) : ℝ :=
  (∑ q ∈ ordinaryPrunedHighMarkIndices N,
    (1 - revisedUpperLongWeight (Real.log (N : ℝ)) q) *
      (sprintChordPrunedVirtualColumn N q bases (sprintChordOmittedSquarePrimes N) /
        ordinarySquareNoHitProbability (sprintChordOmittedSquarePrimes N))) / 2

theorem sprintChord_highMarkPayment_le_virtual {N : ℕ} (bases : Finset ℕ)
    (headValid : (5 : ℝ) ≤ Real.exp ((3 / 32 : ℝ) * Real.log (N : ℝ)))
    (radiusLarge : ∀ q ∈ ordinaryPrunedHighMarkIndices N,
      1 < ordinaryMarkedSquareRadius (Real.log (N : ℝ)) q) :
    ordinaryPrunedHighMarkPayment N bases ≤ sprintChordPrunedHighPayment N bases := by
  unfold ordinaryPrunedHighMarkPayment sprintChordPrunedHighPayment
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply Finset.sum_le_sum
  intro q hq
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr (revisedUpperLongWeight_le_one (Real.log (N : ℝ)) q))
  apply sprintChord_prunedColumn_le_virtual bases (sprintChordOmittedSquarePrimes N) _ headValid (radiusLarge q hq)
  intro p hp
  exact (by decide : 2 < 5).trans (Finset.mem_filter.mp hp).2.1

#print axioms sprintChordSquare_le_virtual
#print axioms sprintChord_prunedColumn_le_virtual
#print axioms sprintChord_highMarkPayment_le_virtual
#print axioms sprintChord_prunedInput_avoids_omitted

end

end UnifiedSievePilot
