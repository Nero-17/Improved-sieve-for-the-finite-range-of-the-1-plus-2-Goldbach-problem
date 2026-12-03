import SprintTailBase
import ChenSections.EulerGamma

namespace UnifiedSievePilot

open Finset Real ChenSections
open scoped BigOperators

noncomputable section

/-- The high marked prime's exact normalized Abel kernel. -/
def sprintTailHighMarkKernel (length : ℝ) (q : ℕ) : ℝ :=
  (1 - revisedUpperLongWeight length q) /
    (((q : ℝ) - 1) * (0.4838 - log (q : ℝ) / length))

/-- The physical high marked payment follows from the actual squarefree
Selberg columns and their weighted reciprocal-prime bound. -/
theorem sprintHighMark_of_columns {N : ℕ} (bases : Finset ℕ)
    (lengthPositive : 0 < log (N : ℝ)) {price : ℝ}
    (selberg : ∀ q ∈ ordinaryPrunedHighMarkIndices N,
      ordinaryPrunedSievedColumn N q bases ≤
        (2 * exp eulerMascheroniConstant * (3 / 32) /
          (((q : ℝ) - 1) * (0.4838 - log (q : ℝ) / log (N : ℝ)))) * sieveScale N)
    (weightedReciprocals : (1.78108 * (3 / 32)) *
      (∑ q ∈ ordinaryPrunedHighMarkIndices N,
        sprintTailHighMarkKernel (log (N : ℝ)) q) ≤ price) :
    ordinaryPrunedHighMarkPayment N bases ≤ price * sieveScale N := by
  let length := log (N : ℝ)
  let marks := ordinaryPrunedHighMarkIndices N
  have numberPositive : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at lengthPositive)
  have scaleNonneg := (sieveScale_pos numberPositive).le
  have denominatorPositive (q : ℕ) (member : q ∈ marks) :
      0 < ((q : ℝ) - 1) * (0.4838 - log (q : ℝ) / length) := by
    have markInfo := (mem_filter.mp (mem_filter.mp member).1).2
    have prime : q.Prime := markInfo.1
    have upper : (q : ℝ) ≤ exp ((65 / 192) * length) := markInfo.2.2
    have one : (1 : ℝ) < q := by exact_mod_cast prime.one_lt
    have logarithm := log_le_log (Nat.cast_pos.mpr prime.pos) upper
    rw [log_exp] at logarithm
    have normalized : log (q : ℝ) / length ≤ 65 / 192 := (div_le_iff₀ lengthPositive).mpr logarithm
    exact mul_pos (sub_pos.mpr one) (by linarith only [normalized])
  have kernelNonneg (q : ℕ) (member : q ∈ marks) : 0 ≤ sprintTailHighMarkKernel length q :=
    div_nonneg (sub_nonneg.mpr (revisedUpperLongWeight_le_one length q)) (denominatorPositive q member).le
  have each (q : ℕ) (member : q ∈ marks) :
      (1 - revisedUpperLongWeight length q) * ordinaryPrunedSievedColumn N q bases ≤
        ((2 * 1.78108 * (3 / 32)) * sprintTailHighMarkKernel length q) * sieveScale N := by
    have product := mul_le_mul_of_nonneg_left (selberg q member)
      (sub_nonneg.mpr (revisedUpperLongWeight_le_one length q))
    have weighted := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right EulerGamma.exp_gamma_bounds.2.le
        (show (0 : ℝ) ≤ 2 * (3 / 32) by norm_num)) (kernelNonneg q member)
    calc
      _ ≤ _ := product
      _ = (exp eulerMascheroniConstant * (2 * (3 / 32)) * sprintTailHighMarkKernel length q) * sieveScale N := by
        unfold sprintTailHighMarkKernel
        ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right weighted scaleNonneg).trans_eq (by ring)
  unfold ordinaryPrunedHighMarkPayment
  change (∑ q ∈ marks, (1 - revisedUpperLongWeight length q) * ordinaryPrunedSievedColumn N q bases) / 2 ≤ _
  calc
    _ ≤ (∑ q ∈ marks, ((2 * 1.78108 * (3 / 32)) * sprintTailHighMarkKernel length q) * sieveScale N) / 2 :=
      div_le_div_of_nonneg_right (sum_le_sum each) (by norm_num)
    _ = ((1.78108 * (3 / 32)) * (∑ q ∈ marks, sprintTailHighMarkKernel length q)) * sieveScale N := by
      rw [← sum_mul, ← mul_sum]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right weightedReciprocals scaleNonneg

theorem sprintTailBase_highMark_of_columns {N : ℕ} (bases : Finset ℕ)
    (lengthLower : 280 ≤ log (N : ℝ))
    (selberg : ∀ q ∈ ordinaryPrunedHighMarkIndices N,
      ordinaryPrunedSievedColumn N q bases ≤
        (2 * exp eulerMascheroniConstant * (3 / 32) /
          (((q : ℝ) - 1) * (0.4838 - log (q : ℝ) / log (N : ℝ)))) * sieveScale N)
    (weightedReciprocals : (1.78108 * (3 / 32)) *
      (∑ q ∈ ordinaryPrunedHighMarkIndices N,
        sprintTailHighMarkKernel (log (N : ℝ)) q) ≤
      sprintTailHighMarkPrincipal + sprintTailOrdinaryHighAbel (log (N : ℝ))) :
    ordinaryPrunedHighMarkPayment N bases ≤
      (sprintTailHighMarkPrincipal + sprintTailOrdinaryHighAbel (log (N : ℝ))) * sieveScale N :=
  sprintHighMark_of_columns bases (by linarith only [lengthLower]) selberg weightedReciprocals

#print axioms sprintHighMark_of_columns
#print axioms sprintTailBase_highMark_of_columns

end

end UnifiedSievePilot
