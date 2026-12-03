import SprintFiniteRow030Assembly
import SprintLowOrdinaryRow030Bridge
import SprintLowOrdinaryRow030MarkedSpectralCertificate79
import SprintLowOrdinaryRow030MarkedSpectralCertificate83

namespace UnifiedSievePilot

open Finset Real ChenSections

private theorem row030_marked_volumes :
    rootVolumeNumerator (rootPrimes 79) = 4396367800451619490018145625 ∧
    rootVolumeNumerator (rootPrimes 83) = 356105791836581178691469795625 := by
  rw [pilotRootPrimes79, row030RootPrimes83]
  decide +kernel

/-- The actual sieve comparison and representation for the thirtieth row. -/
theorem sprintFiniteRow030 [GeneralizedRiemannHypothesis] {N : ℕ}
    (even : Even N) (left : (4691 / 100 : ℝ) ≤ log (N : ℝ)) (right : log (N : ℝ) ≤ 943 / 20) :
    (3 / 10000 : ℝ) * sieveScale N < actualOrdinaryScore N - actualSwitchedScore N ∧
      HasRepresentation N := by
  have positive : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at left)
  refine sprintFiniteRow030_actual_of_low even left right ?_ ?_
  · intro before
    obtain ⟨upper, _, _⟩ := sprintRow030_lowGeometryBefore83 left right before
    have certificate := sprintLowOrdinaryRow030MarkedBandCertificate79 left
      (by convert upper using 1 <;> norm_num)
    have primary := sprintLowOrdinaryRow030MarkedPrimaryPrice79
    have spectral := sprintLowOrdinaryRow030MarkedSpectrumPrice79 (length := log (N : ℝ))
      (by norm_num [Rat.cast_div] at left ⊢; exact left)
    have paid := sprintRow030_lowRefundBefore83_of_bands even left right before (by decide)
      sprintLowOrdinaryRow030MarkedBandAt79 sprintLowOrdinaryRow030MarkedSpectrumAt79
      (by convert certificate using 2 <;> norm_num)
      sprintLowOrdinaryRow030MarkedSpectralCertificate79
      (principalPrice := (540522432164 : ℝ) / 10 ^ 12)
      (spectrumPrice := (13580936571 : ℝ) / 10 ^ 12)
      (by rw [sprintLowOrdinaryRow030MarkedBandSumEq79]; norm_num at primary ⊢; exact primary)
      (by
        rw [sprintLowOrdinaryRow030MarkedSpectralWindowSum79, row030_marked_volumes.1]
        change markedSpectrumCost _ _ _ ≤ _
        norm_num at spectral ⊢
        exact spectral)
    exact paid.trans (mul_le_mul_of_nonneg_right (by norm_num) (sieveScale_pos positive).le)
  · intro after
    obtain ⟨lower, _⟩ := sprintRow030_lowGeometryAfter83 left right after
    have lowerFraction : (47134299 / 1000000 : ℝ) ≤ log (N : ℝ) := by
      convert lower using 1 <;> norm_num
    have primary := sprintLowOrdinaryRow030MarkedPrimaryPrice83
    have spectral := sprintLowOrdinaryRow030MarkedSpectrumPrice83 (length := log (N : ℝ))
      (by norm_num [Rat.cast_div] at lowerFraction ⊢; exact lowerFraction)
    have paid := sprintRow030_lowRefundAfter83_of_bands even left right after (by decide)
      sprintLowOrdinaryRow030MarkedBandAt83 sprintLowOrdinaryRow030MarkedSpectrumAt83
      (by
        convert sprintLowOrdinaryRow030MarkedBandCertificate83 lowerFraction right using 2 <;>
          norm_num)
      sprintLowOrdinaryRow030MarkedSpectralCertificate83
      (principalPrice := (534477986747 : ℝ) / 10 ^ 12)
      (spectrumPrice := (14167510138 : ℝ) / 10 ^ 12)
      (by rw [sprintLowOrdinaryRow030MarkedBandSumEq83]; norm_num at primary ⊢; exact primary)
      (by
        rw [sprintLowOrdinaryRow030MarkedSpectralWindowSum83, row030_marked_volumes.2]
        change markedSpectrumCost _ _ _ ≤ _
        norm_num at spectral ⊢
        exact spectral)
    exact paid.trans (mul_le_mul_of_nonneg_right (by norm_num) (sieveScale_pos positive).le)

#print axioms sprintFiniteRow030

end UnifiedSievePilot
