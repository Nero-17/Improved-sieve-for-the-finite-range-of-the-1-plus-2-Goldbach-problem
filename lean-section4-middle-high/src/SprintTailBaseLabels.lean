import OrdinaryRosser

namespace UnifiedSievePilot

open Real

noncomputable section

/-- The moving real Rosser label is bounded below by a logarithmic label
once the two physical odd-prime products have the indicated ratio. -/
theorem sprintTail_label_ge_log_of_volume_ratio {length factor : ℝ} {prime : ℕ}
    (sample : ℕ → ℝ) (primeLower : 3 ≤ prime) (factorNonnegative : 0 ≤ factor)
    (sampleNonnegative : 0 ≤ sample prime) (sampleUpper : sample prime ≤ 1)
    (ratio : (factor * log (prime : ℝ)) * ordinaryPrimeVolumeBefore (prime : ℝ) ≤
      ((3 / 32) * length) * ordinaryPrimeVolumeBefore (exp ((3 / 32) * length))) :
    factor * log (prime : ℝ) ≤ ordinaryPhysicalLabel length sample prime := by
  have primeReal : (3 : ℝ) ≤ prime := by exact_mod_cast primeLower
  have primeDenominator : 0 < (prime : ℝ) - 1 := by linarith only [primeReal]
  have sampleNonnegativeRatio : 0 ≤ sample prime / ((prime : ℝ) - 1) :=
    div_nonneg sampleNonnegative primeDenominator.le
  have sampleSmall : sample prime / ((prime : ℝ) - 1) < 1 :=
    (div_lt_one primeDenominator).mpr (by linarith only [primeReal, sampleUpper])
  have productPositive := ordinaryPrimeVolumeBefore_pos (prime : ℝ)
  have logNonnegative : 0 ≤ log (prime : ℝ) := log_nonneg (by linarith only [primeReal])
  unfold ordinaryPhysicalLabel
  apply (le_div_iff₀ (mul_pos productPositive (sub_pos.mpr sampleSmall))).mpr
  calc
    _ = ((factor * log (prime : ℝ)) * ordinaryPrimeVolumeBefore (prime : ℝ)) *
          (1 - sample prime / ((prime : ℝ) - 1)) := by ring
    _ ≤ (factor * log (prime : ℝ)) * ordinaryPrimeVolumeBefore (prime : ℝ) :=
      mul_le_of_le_one_right (mul_nonneg (mul_nonneg factorNonnegative logNonnegative) productPositive.le)
        (sub_le_self _ sampleNonnegativeRatio)
    _ ≤ _ := ratio

#print axioms sprintTail_label_ge_log_of_volume_ratio

end

end UnifiedSievePilot
