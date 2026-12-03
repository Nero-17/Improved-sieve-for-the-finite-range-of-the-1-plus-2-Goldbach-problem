import SprintTailOrdinaryHighMarkFinal
import SprintTailOrdinaryAbelSharp
import SprintTailLowMarkAssembly
import SprintTailBaseActual

namespace UnifiedSievePilot

open Real Finset ChenSections
open scoped Classical

noncomputable section

set_option maxHeartbeats 1800000 in
/-- The full ordinary score for the late range, with the only remaining
price being the signed distribution of the actual low Rosser columns. -/
theorem sprintTailOrdinary_actual_of_signed_distribution [GeneralizedRiemannHypothesis] {N : ℕ}
    (even : Even N) (tail : 280 ≤ log (N : ℝ))
    (bases : Finset ℕ) (primeBases : ∀ p ∈ bases, p.Prime) (basesBound : bases.card ≤ 512)
    {distributionError : ℝ}
    (distribution :
      let length := log (N : ℝ)
      let coordinates := ordinaryPrimePrefix ⌊exp ((3 / 32) * length)⌋₊;
      -(distributionError * sieveScale N) ≤
        ordinaryRosserAPError N 1 bases coordinates .lower (ordinaryUnmarkedLevel length) -
          (∑ mark ∈ ordinaryPrunedLowMarkIndices N,
            ordinaryRosserAPError N mark bases coordinates .upper (ordinaryMarkedLevel length mark)) / 2) :
    (0.199464 - distributionError) * sieveScale N ≤ actualOrdinaryScore N := by
  let length := log (N : ℝ)
  let coordinates := ordinaryPrimePrefix ⌊exp ((3 / 32) * length)⌋₊
  have positive : 0 < length := by linarith only [tail]
  have numberPositive : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at tail)
  have head : (7 : ℝ) < exp ((3 / 32) * length) := by
    linarith only [tail, add_one_le_exp ((3 / 32) * length)]
  have low := sprintTailOrdinaryLowNet_of_classical_abelFee even numberPositive positive head bases
    distributionError 0.000011 (sprintTailOrdinaryLowAbel_sharp tail) distribution
  let highPrice := (1.78108 * (3 / 32)) *
    (∑ mark ∈ ordinaryPrunedHighMarkIndices N, sprintTailHighMarkKernel length mark)
  have markedColumn := fun mark member => sprintTailOrdinaryHighMark_GRH (mark := mark) tail member bases primeBases basesBound
  have high := sprintHighMark_of_columns bases positive markedColumn (le_refl highPrice)
  have projected : highPrice ≤ sprintTailHighMarkPrincipal + 0.0000001 := sprintTailOrdinaryHighAbel_sharp tail
  have highScaled := high.trans (mul_le_mul_of_nonneg_right projected (sieveScale_pos numberPositive).le)
  have terminal := sprintTailBase_restoration_GRH bases basesBound tail
  have physical := ordinaryPrunedMangoldtScore_ge_rosserComponents positive head.le bases coordinates
  change sprintTailOrdinaryLowNet N bases coordinates - ordinaryPrunedHighMarkPayment N bases ≤
    ordinaryPrunedMangoldtScore N bases at physical
  have final := actualOrdinaryScore_ge_prunedMangoldt positive bases primeBases
  have scalar : 0.199464 - distributionError ≤
      0.4065696748 - distributionError - 0.000011 -
      (sprintTailHighMarkPrincipal + 0.0000001) - 0.000010 := by
    linarith only [sprintTailHighMarkPrincipal_le]
  have scaled := mul_le_mul_of_nonneg_right scalar (sieveScale_pos numberPositive).le
  unfold sprintTailOrdinaryRestoration at terminal
  simp only [sub_mul] at scaled
  linarith only [scaled, low, highScaled, terminal, physical, final]

#print axioms sprintTailOrdinary_actual_of_signed_distribution

end

end UnifiedSievePilot
