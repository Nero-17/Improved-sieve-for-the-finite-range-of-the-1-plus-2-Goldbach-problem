import SprintCentralVolumeAnchor
import SprintCentralVolumeFinite

namespace UnifiedSievePilot

open Real ChenSections

/-- The directed volume bound for the article's actual ordinary sieve cutoff. -/
theorem sprintCentralVolume_cutoff [GeneralizedRiemannHypothesis] {length : ℝ}
    (lower : 90 ≤ length) :
    (25.2 : ℝ) / length ≤ ordinaryPrimeVolumeBefore (exp ((3 / 32) * length)) / (5 / 16) :=
  central_cutoff_of_finite_grid_and_anchor lower (fun _ => sprintCentralVolume_finite)
    sprintCentralVolumeAnchor_product sprintCentralVolumeAnchor_theta

#print axioms sprintCentralVolume_cutoff

end UnifiedSievePilot
