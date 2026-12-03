import SprintTailDistributionLabelLarge
import SprintTailDistributionLabelFinite

namespace UnifiedSievePilot

open Real ChenSections

/-- Uniform logarithmic floor for the actual sampled predecessor labels in
the late ordinary Rosser distribution, including its finite prime prefix. -/
theorem tail_actual_log_label_ge [GeneralizedRiemannHypothesis] {N prime : ℕ}
    (tail : 280 ≤ log (N : ℝ)) (primeTrue : prime.Prime) (primeLower : 13 ≤ prime)
    (sample : ℕ → ℝ) (sampleLower : 0 ≤ sample prime) (sampleUpper : sample prime ≤ 1) :
    0.9986 * log (prime : ℝ) ≤ ordinaryPhysicalLabel (log (N : ℝ)) sample prime := by
  rcases lt_or_ge prime 4559 with small | large
  · have atPrime := tail_log_times_oddPrime_volume_small primeTrue primeLower small
    have cutoffPositive : 0 < (3 / 32 : ℝ) * log (N : ℝ) := by linarith only [tail]
    have actual := (div_le_iff₀ cutoffPositive).mp (sprintTailOrdinaryPrimeVolume_sharp tail)
    apply sprintTail_label_ge_log_of_volume_ratio sample (by omega) (by norm_num) sampleLower sampleUpper
    calc
      _ = 0.9986 * (log (prime : ℝ) * ordinaryPrimeVolumeBefore (prime : ℝ)) := by ring
      _ ≤ 0.9986 * 0.741 := mul_le_mul_of_nonneg_left atPrime (by norm_num)
      _ ≤ 0.740 := by norm_num
      _ ≤ _ := by simpa only [mul_comm] using actual
  · exact tail_actual_log_label_ge_large tail large sample sampleLower sampleUpper

#print axioms tail_actual_log_label_ge

end UnifiedSievePilot
