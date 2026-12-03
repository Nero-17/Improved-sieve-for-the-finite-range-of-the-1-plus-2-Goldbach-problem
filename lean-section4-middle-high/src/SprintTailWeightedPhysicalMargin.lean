import SprintTailPhysicalMargin

namespace UnifiedSievePilot

open Finset Real ChenSections
open scoped Classical

noncomputable section

/-- The signed ordinary Rosser AP error before dividing by the sieve scale. -/
def sprintTailSignedOrdinaryAPError (N : ℕ) (bases : Finset ℕ) : ℝ :=
  let length := log (N : ℝ)
  let coordinates := ordinaryPrimePrefix ⌊exp ((3 / 32) * length)⌋₊
  ordinaryRosserAPError N 1 bases coordinates .lower (ordinaryUnmarkedLevel length) -
    (∑ mark ∈ ordinaryPrunedLowMarkIndices N,
      ordinaryRosserAPError N mark bases coordinates .upper (ordinaryMarkedLevel length mark)) / 2

/-- Direct tail margin consumer for the weighted actual AP estimate.
The distribution witness is the absolute physical error divided by the
positive sieve scale. -/
theorem sprintTail_range_margin_of_weighted_actual_AP [GeneralizedRiemannHypothesis]
    (bases : Finset ℕ) (basesPrime : ∀ p ∈ bases, p.Prime) (basesSmall : bases.card ≤ 512)
    (weighted : ∀ N : ℕ, Even N → 280 ≤ log (N : ℝ) → log (N : ℝ) ≤ 4600 →
      log (N : ℝ) * exp (0.0015 * (log (N : ℝ) - 108)) *
        |sprintTailSignedOrdinaryAPError N bases| ≤ 1.214 * sieveScale N) :
    SprintRangeMargin 280 4600 := by
  apply sprintTail_range_margin_of_signed_distribution
  intro N even tail upper
  have positiveN : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at tail)
  have positiveScale := sieveScale_pos positiveN
  refine ⟨bases, |sprintTailSignedOrdinaryAPError N bases| / sieveScale N, basesPrime, basesSmall, ?_, ?_⟩
  · rw [← mul_div_assoc]
    exact (div_le_iff₀ positiveScale).mpr (weighted N even tail upper)
  · change -((|sprintTailSignedOrdinaryAPError N bases| / sieveScale N) * sieveScale N) ≤
      sprintTailSignedOrdinaryAPError N bases
    rw [div_mul_cancel₀ _ positiveScale.ne']
    exact neg_abs_le _

#print axioms sprintTail_range_margin_of_weighted_actual_AP

end

end UnifiedSievePilot
