import SprintTailDistributionMertensUpper

namespace UnifiedSievePilot

open Finset Real ChenSections UpperProduct LowerRowProof
open private tail_primeLoss_tsum_after from SprintTailDistributionMertensUpper

noncomputable section

private theorem centralOrdinary_mertens_primeLoss_partial {cutoff : ℕ} (lower : 31622 ≤ cutoff) :
    eulerMascheroniConstant - meisselMertensConstant - 0.0000633 ≤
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
  have finalCorrection : (∑' j : ℕ, primeLoss (cutoff + j)) ≤ 0.0000633 := correction.trans (by
    have lowerReal : (31622 : ℝ) ≤ cutoff := by exact_mod_cast lower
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

private theorem centralOrdinary_mertens_reciprocal_lower [GeneralizedRiemannHypothesis]
    {cutoff : ℕ} (lower : 31622 ≤ cutoff) :
    log (log (cutoff : ℝ)) + meisselMertensConstant - 0.0002537 ≤
      ∑ p ∈ primesBelow (cutoff : ℝ), 1 / (p : ℝ) := by
  have lowerReal : (31622 : ℝ) ≤ cutoff := by exact_mod_cast lower
  have inclusive := centralHarmonicPrefix_low_defect_ge ((by norm_num : (4559 : ℝ) ≤ 31622).trans lowerReal)
  have exactPrefix : centralHarmonicPrefix (cutoff : ℝ) =
      (∑ p ∈ primesBelow (cutoff : ℝ), 1 / (p : ℝ)) +
        (if cutoff.Prime then 1 / (cutoff : ℝ) else 0) := by
    unfold centralHarmonicPrefix primesBelow
    rw [show ⌊(cutoff : ℝ)⌋₊ = cutoff by simp, show ⌈(cutoff : ℝ)⌉₊ = cutoff by simp]
    rw [show Icc 0 cutoff = range (cutoff + 1) by ext p; simp]
    simp only [sum_filter, sum_range_succ]
  have jump : (if cutoff.Prime then 1 / (cutoff : ℝ) else 0) ≤ 0.0000317 := by
    split_ifs
    · exact (div_le_iff₀ (show 0 < (cutoff : ℝ) by linarith only [lowerReal])).mpr
        (by linarith only [lowerReal])
    · norm_num
  rw [exactPrefix] at inclusive
  linarith only [inclusive, jump]

/-- Upper Mertens product with the strict cutoff and the exact prime
reciprocal discrepancy needed by the ordinary Rosser label. -/
theorem centralOrdinary_mertens_primeProduct_times_log_upper [GeneralizedRiemannHypothesis]
    {cutoff : ℕ} (lower : 31622 ≤ cutoff) :
    log (cutoff : ℝ) * (∏ p ∈ primesBelow (cutoff : ℝ), mertensFactor p) ≤
      exp (-eulerMascheroniConstant) * exp 0.000317 := by
  have cutoffReal : (31622 : ℝ) ≤ cutoff := by exact_mod_cast lower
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
  have lowerLog : eulerMascheroniConstant + log (log (cutoff : ℝ)) - 0.000317 ≤ logs := by
    linarith only [logsEq, centralOrdinary_mertens_primeLoss_partial lower, centralOrdinary_mertens_reciprocal_lower lower]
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
    _ ≤ log (cutoff : ℝ) * exp (-(eulerMascheroniConstant + log (log (cutoff : ℝ)) - 0.000317)) :=
      mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg lowerLog)) logPositive.le
    _ = _ := by
      rw [show -(eulerMascheroniConstant + log (log (cutoff : ℝ)) - 0.000317) =
        -eulerMascheroniConstant + 0.000317 - log (log (cutoff : ℝ)) by ring,
        exp_sub, exp_add, exp_log logPositive]
      field_simp [logPositive.ne']

#print axioms centralOrdinary_mertens_primeProduct_times_log_upper

end
end UnifiedSievePilot
