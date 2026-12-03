import SprintCentralVolumeCells01
import SprintCentralVolumeCells02
import SprintCentralVolumeCells03
import SprintCentralVolumeCells04
import SprintCentralVolumeCells05
import SprintCentralVolumeCells06
import SprintCentralVolumeCells07
import SprintCentralVolumeCells08
import SprintCentralVolumeBound16384

namespace UnifiedSievePilot

/-- The actual finite ordinary sieve volume on the complete central interval. -/
theorem sprintCentralVolume_finite {point : ℝ} (inside : point ∈ Set.Icc 4500 16384) :
    (0.73828125 : ℝ) ≤ ordinaryPrimeVolumeBefore point * Real.log point := by
  rcases lt_or_eq_of_le inside.2 with below | rfl
  · exact (centralVolumeIco_join sprintCentralVolumeCells01
        (centralVolumeIco_join sprintCentralVolumeCells02
          (centralVolumeIco_join sprintCentralVolumeCells03
            (centralVolumeIco_join sprintCentralVolumeCells04
              (centralVolumeIco_join sprintCentralVolumeCells05
                (centralVolumeIco_join sprintCentralVolumeCells06
                  (centralVolumeIco_join sprintCentralVolumeCells07
                    sprintCentralVolumeCells08))))))) ⟨inside.1, below⟩
  · exact (by norm_num : (0.73828125 : ℝ) ≤ 0.74062).trans sprintCentralVolumeAnchor_product

#print axioms sprintCentralVolume_finite

end UnifiedSievePilot
