import SprintChordVolume

namespace UnifiedSievePilot

open Real Finset
open scoped BigOperators Classical

noncomputable section

theorem sprintChordVirtualColumn_nonneg (N mark : ℕ) (bases : Finset ℕ) :
    0 ≤ sprintChordPrunedVirtualColumn N mark bases (sprintChordOmittedSquarePrimes N) := by
  unfold sprintChordPrunedVirtualColumn
  dsimp only
  apply Finset.sum_nonneg
  intro input member
  apply mul_nonneg (ordinaryMangoldtWeight_nonneg (Finset.mem_range.mp (Finset.mem_filter.mp member).1))
  apply div_nonneg _ (sq_nonneg _)
  unfold sprintChordVirtualNumerator
  apply Finset.sum_nonneg
  intro mask _
  apply mul_nonneg _ (sq_nonneg _)
  apply Finset.prod_nonneg
  intro p hp
  have raw : 5 < p := (Finset.mem_filter.mp hp).2.1
  have large : (5 : ℝ) < p := by exact_mod_cast raw
  have denominator : 0 ≤ (p : ℝ) - 1 := by linarith only [large]
  split
  · exact div_nonneg zero_le_one denominator
  · exact div_nonneg (by linarith only [large]) denominator

/-- Transport a bound on the projected physical column to the actual sieve
scale, with the head and all missing coordinates normalized together. -/
theorem sprintChordNormalizedColumn_le {N mark : ℕ} (positive : 0 < N) (markLarge : 1 < mark)
    (bases : Finset ℕ) (headValid : (5 : ℝ) ≤ exp ((3 / 32 : ℝ) * log (N : ℝ)))
    (radiusLarge : 1 < ordinaryMarkedSquareRadius (log (N : ℝ)) mark) {height : ℝ}
    (projectedBound : sprintChordPrunedVirtualColumn N mark bases (sprintChordOmittedSquarePrimes N) ≤
      (ordinaryHighActiveHeadVolume N * ((N : ℝ) / 6 / ((mark : ℝ) - 1))) * height) :
    ordinaryPrunedSievedColumn N mark bases ≤
      sieveScale N * ((3 / 8 : ℝ) / ordinaryPrimeVolumeBefore (exp ((3 / 32 : ℝ) * log (N : ℝ)))) *
        (1 / ((mark : ℝ) - 1)) * height := by
  let omitted := sprintChordOmittedSquarePrimes N
  have aboveTwo : ∀ p ∈ omitted, 2 < p :=
    fun _ member => (by decide : 2 < 5).trans (Finset.mem_filter.mp member).2.1
  have probabilityPositive := ordinarySquareNoHitProbability_pos aboveTwo
  have markDenominator : 0 < (mark : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast markLarge)
  have headPositive : 0 < ordinaryHighActiveHeadVolume N := by
    unfold ordinaryHighActiveHeadVolume
    apply Finset.prod_pos
    intro p hp
    have inside := (Finset.mem_filter.mp hp).1
    simp only [Finset.mem_insert, Finset.mem_singleton] at inside
    rcases inside with rfl | rfl <;> norm_num
  have numberPositive : (0 : ℝ) < N := Nat.cast_pos.mpr positive
  have heightNonnegative : 0 ≤ height := by
    by_contra! negative
    have impossible := mul_neg_of_pos_of_neg
      (mul_pos headPositive (div_pos (by positivity : 0 < (N : ℝ) / 6) markDenominator)) negative
    exact (not_lt_of_ge ((sprintChordVirtualColumn_nonneg N mark bases).trans projectedBound)) impossible
  calc
    _ ≤ sprintChordPrunedVirtualColumn N mark bases omitted / ordinarySquareNoHitProbability omitted :=
      sprintChord_prunedColumn_le_virtual bases omitted aboveTwo headValid radiusLarge
    _ ≤ ((ordinaryHighActiveHeadVolume N * ((N : ℝ) / 6 / ((mark : ℝ) - 1))) * height) /
          ordinarySquareNoHitProbability omitted := div_le_div_of_nonneg_right projectedBound probabilityPositive.le
    _ = (((N : ℝ) / 6) * ordinaryHighActiveHeadVolume N / ordinarySquareNoHitProbability omitted) *
          ((1 / ((mark : ℝ) - 1)) * height) := by ring
    _ ≤ (((3 / 8 : ℝ) / ordinaryPrimeVolumeBefore (exp ((3 / 32 : ℝ) * log (N : ℝ)))) * sieveScale N) *
          ((1 / ((mark : ℝ) - 1)) * height) :=
      mul_le_mul_of_nonneg_right (sprintChordVirtualPrincipalNormalization positive headValid)
        (mul_nonneg (div_nonneg zero_le_one markDenominator.le) heightNonnegative)
    _ = _ := by ring

#print axioms sprintChordVirtualColumn_nonneg
#print axioms sprintChordNormalizedColumn_le

end

end UnifiedSievePilot
