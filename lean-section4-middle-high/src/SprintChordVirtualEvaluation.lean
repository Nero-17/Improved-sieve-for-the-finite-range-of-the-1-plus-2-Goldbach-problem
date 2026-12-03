import SprintChordProjection
import SprintChordCenteredTerm

namespace UnifiedSievePilot

open Finset
open scoped BigOperators Classical

noncomputable section

private theorem sprintChord_square_finite_sum (support : Finset ℕ) (value : ℕ → ℝ) :
    (∑ m ∈ support, value m) ^ 2 = ∑ m ∈ support, ∑ n ∈ support, value m * value n := by
  rw [pow_two, Finset.sum_mul]
  simp_rw [Finset.mul_sum]

def sprintChordPairExpectation (left right omitted : Finset ℕ) (hit : ℕ → Prop) : ℝ :=
  ∑ mask ∈ omitted.powerset,
    (∏ p ∈ omitted, if p ∈ mask then 1 / ((p : ℝ) - 1) else ((p : ℝ) - 2) / ((p : ℝ) - 1)) *
    ((∏ p ∈ left, ordinaryCentered p (hit p ∨ p ∈ mask)) *
      ∏ p ∈ right, ordinaryCentered p (hit p ∨ p ∈ mask))

theorem sprintChordVirtualNumerator_eq_sumPairs (radius ceiling : ℝ) (omitted : Finset ℕ) (hit : ℕ → Prop) :
    sprintChordVirtualNumerator radius ceiling omitted hit =
      ∑ m ∈ sprintChordSquareSupport radius ceiling, ∑ n ∈ sprintChordSquareSupport radius ceiling,
        sprintChordSquareCoefficient radius m * sprintChordSquareCoefficient radius n *
          sprintChordPairExpectation m.primeFactors n.primeFactors omitted hit := by
  unfold sprintChordVirtualNumerator sprintChordSquareNumerator sprintChordPairExpectation
  conv_lhs => simp only [sprintChord_square_finite_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro m _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro mask _
  ring

def sprintChordPairPhysical (N mark : ℕ) (bases left right : Finset ℕ) : ℝ :=
  ∑ n ∈ ordinaryPrunedHighHeadInputs N mark bases, ordinaryMangoldtWeight N n *
    sprintChordPairExpectation left right (sprintChordOmittedSquarePrimes N) (fun p => p ∣ N - n)

/-- The analytical price of the full ordinary square is reduced to its
pairwise prices on the actual pruned high marked progression. -/
theorem sprintChordPrunedVirtualColumn_eq_sumPairs {N mark : ℕ} (bases : Finset ℕ)
    (radiusLarge : 1 < ordinaryMarkedSquareRadius (Real.log (N : ℝ)) mark) :
    let radius := ordinaryMarkedSquareRadius (Real.log (N : ℝ)) mark
    let ceiling := Real.exp ((3 / 32 : ℝ) * Real.log (N : ℝ))
    sprintChordPrunedVirtualColumn N mark bases (sprintChordOmittedSquarePrimes N) *
        sprintChordSquareNormalizer radius ceiling ^ 2 =
      ∑ m ∈ sprintChordSquareSupport radius ceiling, ∑ n ∈ sprintChordSquareSupport radius ceiling,
        sprintChordSquareCoefficient radius m * sprintChordSquareCoefficient radius n *
          sprintChordPairPhysical N mark bases m.primeFactors n.primeFactors := by
  dsimp only
  unfold sprintChordPrunedVirtualColumn sprintChordPairPhysical
  dsimp only
  have positive := sprintChordSquareNormalizer_pos
    (ceiling := Real.exp ((3 / 32 : ℝ) * Real.log (N : ℝ))) radiusLarge
  have nonzero := (pow_pos positive 2).ne'
  rw [Finset.sum_mul]
  conv_lhs => simp only [mul_assoc, div_mul_cancel₀ _ nonzero,
    sprintChordVirtualNumerator_eq_sumPairs, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro m _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro input _
  ring

/-- The actual pair column is the signed sum of physically active
multilinear marked character columns. -/
theorem sprintChordPairPhysical_eq_centered {N mark : ℕ} (bases left right : Finset ℕ) :
    sprintChordPairPhysical N mark bases left right =
      ∑ chosen ∈ (left ∩ right).powerset,
        let selected := ((left \ right) ∪ (right \ left)) ∪ chosen
        ((∏ p ∈ chosen, -((p : ℝ) - 3)) * (∏ p ∈ (left ∩ right) \ chosen, ((p : ℝ) - 2))) *
          (if Disjoint selected (sprintChordOmittedSquarePrimes N) then
            (sprintChordCenteredPhysicalTerm N mark bases selected).re else 0) := by
  unfold sprintChordPairPhysical sprintChordPairExpectation
  have large (p : ℕ) (hp : p ∈ sprintChordOmittedSquarePrimes N) : 2 < p :=
    (by decide : 2 < 5).trans (Finset.mem_filter.mp hp).2.1
  calc
    _ = ∑ input ∈ ordinaryPrunedHighHeadInputs N mark bases, ordinaryMangoldtWeight N input *
      ∑ chosen ∈ (left ∩ right).powerset,
        let selected := ((left \ right) ∪ (right \ left)) ∪ chosen
        ((∏ p ∈ chosen, -((p : ℝ) - 3)) * (∏ p ∈ (left ∩ right) \ chosen, ((p : ℝ) - 2))) *
          (if Disjoint selected (sprintChordOmittedSquarePrimes N) then
            ∏ p ∈ selected, ordinaryCentered p (p ∣ N - input) else 0) := by
      apply Finset.sum_congr rfl
      intro input member
      rw [sprintChord_virtualPair_expansion left right _ large _ (sprintChord_prunedInput_avoids_omitted member)]
    _ = _ := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro chosen _
      split
      · rename_i active
        unfold sprintChordCenteredPhysicalTerm
        simp only [Complex.re_sum, ← Complex.ofReal_prod, ← Complex.ofReal_mul, Complex.ofReal_re]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro input _
        ring
      · rename_i inactive
        simp [inactive]

#print axioms sprintChordVirtualNumerator_eq_sumPairs
#print axioms sprintChordPrunedVirtualColumn_eq_sumPairs
#print axioms sprintChordPairPhysical_eq_centered

end

end UnifiedSievePilot
