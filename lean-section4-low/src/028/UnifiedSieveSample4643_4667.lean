import UnifiedSieveSampleKernel
import SwitchedRadialBinnedCertificate
import PilotZetaHighTheta

namespace UnifiedSievePilot

open Real ChenSections

noncomputable section

theorem switchedPilot_highTheta [GeneralizedRiemannHypothesis] : SwitchedLongHighTheta := by
  intro x lower upper
  have lower' : (10 : ℝ) ^ 9 ≤ x := by norm_num; exact lower
  have upper' : x ≤ (10 : ℝ) ^ 12 := by norm_num; exact upper
  exact ChenSections.PilotZetaSmoothing.pilot_theta_high_to_one_trillion x lower' upper'

/-- The actual unified sieve has a strict normalized gap on the sample
cell, and yields the claimed representation of every even integer there. -/
theorem unifiedSieveSample_4643_4667 [GeneralizedRiemannHypothesis] {N : ℕ}
    (even : Even N) (left : 46.43 ≤ log (N : ℝ)) (right : log (N : ℝ) ≤ 46.67) :
    (3 / 10000 : ℝ) * sieveScale N < actualOrdinaryScore N - actualSwitchedScore N ∧
      HasRepresentation N :=
  unifiedSieveSample_4643_4667_of_highTheta_radial even left right switchedPilot_highTheta
    switchedRadialBeforeCutoff_le_binnedCertificate

#print axioms switchedPilot_highTheta
#print axioms unifiedSieveSample_4643_4667

end

end UnifiedSievePilot
