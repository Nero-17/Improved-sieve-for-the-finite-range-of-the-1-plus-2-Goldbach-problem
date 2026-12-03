import SprintTailOrdinaryVolumeSharp
import SprintCentralAbelLowActualPrice
import ChenSections.UpperSupport

namespace UnifiedSievePilot

open Finset Real ChenSections UpperProduct LowerRowProof
open scoped BigOperators

noncomputable section

set_option linter.concreteInstances false

private theorem tail_primeLoss_tsum_after {cutoff : ℕ} (lower : 2 ≤ cutoff) :
    (∑' j : ℕ, primeLoss (cutoff + j)) ≤ 2 / ((cutoff : ℝ) - 1) := by
  apply Real.tsum_le_of_sum_range_le (fun j => (loss_bounds (cutoff + j)).1)
  intro count
  have bound := ChenSections.UpperSupport.reciprocal_square_telescope cutoff count lower
  have upper := mul_le_mul_of_nonneg_left bound (show (0 : ℝ) ≤ 2 by norm_num)
  rw [Finset.mul_sum] at upper
  calc
    _ ≤ ∑ j ∈ range count, 2 * (1 / ((cutoff : ℝ) + j) ^ 2) := by
      apply sum_le_sum
      intro j _
      simpa only [Nat.cast_add] using (loss_bounds (cutoff + j)).2
    _ ≤ _ := upper.trans (by
      have nonnegative : 0 ≤ 1 / ((cutoff : ℝ) + count - 1) := by
        have h : (2 : ℝ) ≤ cutoff := by exact_mod_cast lower
        exact div_nonneg (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) count])
      calc
        _ ≤ 2 * (1 / ((cutoff : ℝ) - 1)) :=
          mul_le_mul_of_nonneg_left (sub_le_self _ nonnegative) (by norm_num)
        _ = _ := by ring)

private theorem tail_mertens_primeLoss_partial {cutoff : ℕ} (lower : 4559 ≤ cutoff) :
    eulerMascheroniConstant - meisselMertensConstant - 0.00044 ≤
      ∑ p ∈ primesBelow (cutoff : ℝ), primeLoss p := by
  have expression : meisselMertensConstant = eulerMascheroniConstant - ∑' p : ℕ, primeLoss p := by
    unfold meisselMertensConstant
    have opposite : (fun p : ℕ => if p.Prime then log (1 - 1 / (p : ℝ)) + 1 / (p : ℝ) else 0) =
        fun p => -primeLoss p := by
      funext p
      by_cases prime : p.Prime <;> simp [prime, primeLoss] <;> ring
    rw [opposite, tsum_neg]
    ring
  have decomposition := loss_summable.sum_add_tsum_nat_add cutoff
  have correction := tail_primeLoss_tsum_after (show 2 ≤ cutoff by omega)
  have finalCorrection : (∑' j : ℕ, primeLoss (cutoff + j)) ≤ 0.00044 := correction.trans (by
    have lowerReal : (4559 : ℝ) ≤ cutoff := by exact_mod_cast lower
    apply (div_le_iff₀ (show 0 < (cutoff : ℝ) - 1 by linarith only [lowerReal])).mpr
    linarith only [lowerReal])
  have exactSet : (∑ p ∈ range cutoff, primeLoss p) = ∑ p ∈ primesBelow (cutoff : ℝ), primeLoss p := by
    simp only [primesBelow, Nat.ceil_natCast, sum_filter, primeLoss]
    apply sum_congr rfl
    intro p _
    split <;> simp_all
  rw [exactSet] at decomposition
  simp_rw [Nat.add_comm cutoff] at finalCorrection
  linarith only [expression, decomposition, finalCorrection]

private theorem tail_mertens_reciprocal_lower [GeneralizedRiemannHypothesis]
    {cutoff : ℕ} (lower : 4559 ≤ cutoff) :
    log (log (cutoff : ℝ)) + meisselMertensConstant - 0.000442 ≤
      ∑ p ∈ primesBelow (cutoff : ℝ), 1 / (p : ℝ) := by
  have lowerReal : (4559 : ℝ) ≤ cutoff := by exact_mod_cast lower
  have inclusive := centralHarmonicPrefix_low_defect_ge lowerReal
  have exactPrefix : centralHarmonicPrefix (cutoff : ℝ) =
      (∑ p ∈ primesBelow (cutoff : ℝ), 1 / (p : ℝ)) +
        (if cutoff.Prime then 1 / (cutoff : ℝ) else 0) := by
    unfold centralHarmonicPrefix primesBelow
    rw [show ⌊(cutoff : ℝ)⌋₊ = cutoff by simp, show ⌈(cutoff : ℝ)⌉₊ = cutoff by simp]
    rw [show Icc 0 cutoff = range (cutoff + 1) by ext p; simp]
    simp only [sum_filter, sum_range_succ]
  have jump : (if cutoff.Prime then 1 / (cutoff : ℝ) else 0) ≤ 0.00022 := by
    split_ifs
    · exact (div_le_iff₀ (show 0 < (cutoff : ℝ) by linarith only [lowerReal])).mpr
        (by linarith only [lowerReal])
    · norm_num
  rw [exactPrefix] at inclusive
  linarith only [inclusive, jump]

/-- Upper Mertens product with the strict cutoff and the exact prime
reciprocal discrepancy needed by the ordinary Rosser label. -/
theorem tail_mertens_primeProduct_times_log_upper [GeneralizedRiemannHypothesis]
    {cutoff : ℕ} (lower : 4559 ≤ cutoff) :
    log (cutoff : ℝ) * (∏ p ∈ primesBelow (cutoff : ℝ), mertensFactor p) ≤
      exp (-eulerMascheroniConstant) * exp 0.00089 := by
  have cutoffReal : (4559 : ℝ) ≤ cutoff := by exact_mod_cast lower
  have logPositive : 0 < log (cutoff : ℝ) := log_pos (by linarith only [cutoffReal])
  let logs := ∑ p ∈ primesBelow (cutoff : ℝ), -log (mertensFactor p)
  have logsEq : logs = (∑ p ∈ primesBelow (cutoff : ℝ), primeLoss p) +
      (∑ p ∈ primesBelow (cutoff : ℝ), 1 / (p : ℝ)) := by
    unfold logs
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro p member
    unfold primeLoss mertensFactor
    rw [ite_eq_left (mem_primesBelow.mp member).1]
    ring
  have lowerLog : eulerMascheroniConstant + log (log (cutoff : ℝ)) - 0.00089 ≤ logs := by
    linarith only [logsEq, tail_mertens_primeLoss_partial lower, tail_mertens_reciprocal_lower lower]
  have product : (∏ p ∈ primesBelow (cutoff : ℝ), mertensFactor p) = exp (-logs) := by
    unfold logs
    rw [← sum_neg_distrib, exp_sum]
    apply prod_congr rfl
    intro p member
    have above : (1 : ℝ) < p := by exact_mod_cast (mem_primesBelow.mp member).1.one_lt
    rw [neg_neg, exp_log]
    unfold mertensFactor
    exact sub_pos.mpr ((div_lt_one (by linarith only [above])).mpr above)
  rw [product]
  calc
    _ ≤ log (cutoff : ℝ) * exp (-(eulerMascheroniConstant + log (log (cutoff : ℝ)) - 0.00089)) :=
      mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg lowerLog)) logPositive.le
    _ = _ := by
      rw [show -(eulerMascheroniConstant + log (log (cutoff : ℝ)) - 0.00089) =
        -eulerMascheroniConstant + 0.00089 - log (log (cutoff : ℝ)) by ring,
        exp_sub, exp_add, exp_log logPositive]
      field_simp [logPositive.ne']

#print axioms tail_mertens_primeProduct_times_log_upper

end
end UnifiedSievePilot
