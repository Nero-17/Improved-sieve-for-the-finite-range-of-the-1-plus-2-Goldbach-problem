import SprintTailOrdinaryVolumeSharp

namespace UnifiedSievePilot

open Real ChenSections

/-- The real tested label pays the manuscript's last-prime exponential charge
after division by a uniform predecessor label floor. -/
theorem tail_actualLastPrime_charge [GeneralizedRiemannHypothesis] {N prime : ℕ}
    (tail : 280 ≤ log (N : ℝ)) (primeAbove : 2 < prime)
    (sample : ℕ → ℝ) (sampleUpper : sample prime ≤ 1) :
    (3 * 0.7397 / (0.9987 * ordinaryPrimeVolumeBefore (prime : ℝ))) /
      (1 - sample prime / ((prime : ℝ) - 1)) ≤
      3 * ordinaryPhysicalLabel (log (N : ℝ)) sample prime / 0.9986 := by
  have cutoffPositive : 0 < (3 / 32 : ℝ) * log (N : ℝ) := by linarith only [tail]
  have actual := (div_le_iff₀ cutoffPositive).mp (sprintTailOrdinaryPrimeVolume_sharp tail)
  have primeReal : (2 : ℝ) < prime := by exact_mod_cast primeAbove
  have denominator : 0 < 1 - sample prime / ((prime : ℝ) - 1) :=
    sub_pos.mpr ((div_lt_one (by linarith only [primeReal])).mpr
      (by linarith only [primeReal, sampleUpper]))
  have volume := ordinaryPrimeVolumeBefore_pos (prime : ℝ)
  have combined : 0 < ordinaryPrimeVolumeBefore (prime : ℝ) *
      (1 - sample prime / ((prime : ℝ) - 1)) := mul_pos volume denominator
  unfold ordinaryPhysicalLabel
  calc
    _ = (3 * 0.7397 / 0.9987) / (ordinaryPrimeVolumeBefore (prime : ℝ) *
          (1 - sample prime / ((prime : ℝ) - 1))) := by
      field_simp [volume.ne', denominator.ne']
    _ ≤ (3 * (0.740 : ℝ) / 0.9986) / (ordinaryPrimeVolumeBefore (prime : ℝ) *
          (1 - sample prime / ((prime : ℝ) - 1))) := div_le_div_of_nonneg_right (by norm_num) combined.le
    _ ≤ _ := by
      have direction := mul_le_mul_of_nonneg_left actual (show (0 : ℝ) ≤ 3 / 0.9986 by norm_num)
      have divided := div_le_div_of_nonneg_right direction combined.le
      convert divided using 1 <;> ring

#print axioms tail_actualLastPrime_charge

end UnifiedSievePilot
