import RowAssembly
import MissingPrimes

namespace UnifiedSievePilot

open Finset Real

noncomputable section

def switchedOmittedHalfMark (N : ℕ) (radius : ℝ) : ℝ :=
  (∑ p ∈ omittedSwitchedPrimes N radius, 1 / ((p : ℝ) - 1)) / 2

/-- Both physical estimates can carry the same term for primes dividing N.
The ordinary side earns it from the omitted half marks and the switched side
pays it in the denominator. -/
structure SieveRow.PairedBounds (row : SieveRow) (refund : ℕ → ℝ) : Prop where
  ordinary : ∀ N, Even N → row.Contains N →
    (row.ordinaryLower : ℝ) * sieveScale N + refund N ≤ actualOrdinaryScore N
  switched : ∀ N, Even N → row.Contains N →
    actualSwitchedScore N ≤ (row.switchedUpper : ℝ) * sieveScale N + refund N

theorem SieveRow.margin_of_pairedBounds {row : SieveRow} {refund : ℕ → ℝ}
    (bounds : row.PairedBounds refund) {N : ℕ} (even : Even N) (contains : row.Contains N) :
    ((row.ordinaryLower : ℝ) - (row.switchedUpper : ℝ)) * sieveScale N ≤
      actualOrdinaryScore N - actualSwitchedScore N := by
  have comparison := sub_le_sub (bounds.ordinary N even contains) (bounds.switched N even contains)
  rw [sub_mul]
  linarith only [comparison]

theorem SieveRow.strict_margin_of_pairedBounds {row : SieveRow} {refund : ℕ → ℝ}
    (bounds : row.PairedBounds refund) (positiveLeft : 0 < row.left) {margin : ℚ}
    (gap : margin < row.ordinaryLower - row.switchedUpper)
    {N : ℕ} (even : Even N) (contains : row.Contains N) :
    (margin : ℝ) * sieveScale N < actualOrdinaryScore N - actualSwitchedScore N := by
  have left : (0 : ℝ) < (row.left : ℝ) := by exact_mod_cast positiveLeft
  have positiveLength := left.trans_le contains.1
  have positiveNumber : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at positiveLength)
  have realGap : (margin : ℝ) < (row.ordinaryLower : ℝ) - (row.switchedUpper : ℝ) := by exact_mod_cast gap
  exact (mul_lt_mul_of_pos_right realGap (sieveScale_pos positiveNumber)).trans_le
    (row.margin_of_pairedBounds bounds even contains)

/-- A validated pair of sample-price theorems supplies both the physical
numerical margin and the prime representation for each even integer in the cell. -/
theorem sample_actual_margin_and_representation {refund : ℕ → ℝ}
    (bounds : sampleRow.PairedBounds refund) {N : ℕ} (even : Even N) (contains : sampleRow.Contains N) :
    (3 / 10000 : ℝ) * sieveScale N < actualOrdinaryScore N - actualSwitchedScore N ∧
      HasRepresentation N := by
  have strict := sampleRow.strict_margin_of_pairedBounds bounds
    (by norm_num [sampleRow]) sampleRow_exact_margin.2 even contains
  have left : (0 : ℝ) < (sampleRow.left : ℝ) := by norm_num [sampleRow]
  have positiveLength := left.trans_le contains.1
  have positiveNumber : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at positiveLength)
  have positiveMargin : 0 < ((3 / 10000 : ℚ) : ℝ) * sieveScale N :=
    mul_pos (by norm_num) (sieveScale_pos positiveNumber)
  refine ⟨?_, representation_of_actual_scores positiveLength (sub_pos.mp (positiveMargin.trans strict))⟩
  push_cast at strict
  exact strict

#print axioms SieveRow.strict_margin_of_pairedBounds
#print axioms sample_actual_margin_and_representation

end

end UnifiedSievePilot
