import SprintCentralVolumeGrid

namespace UnifiedSievePilot

private def volumeCells : List CentralVolumeDirectedCell := [
  ⟨15215, 15382, 13, 96300370623, 76818217222726346⟩,
  ⟨15382, 15551, 13, 96409532736, 76733800078803024⟩,
  ⟨15551, 15722, 13, 96518802242, 76650370687598179⟩,
  ⟨15722, 15894, 13, 96628162843, 76548531124044548⟩,
  ⟨15894, 16068, 13, 96736969585, 76467138011142661⟩,
  ⟨16068, 16244, 13, 96845849954, 76381947110503825⟩,
  ⟨16244, 16384, 13, 96954788888, 76321120970275863⟩
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem cellsChecked : centralVolumeGridCheck 15215 16384 volumeCells = true := by
  decide +kernel

theorem sprintCentralVolumeCells08 {point : ℝ} (inside : point ∈ Set.Ico 15215 16384) :
    (0.73828125 : ℝ) ≤ ordinaryPrimeVolumeBefore point * Real.log point :=
  centralVolumeGridCheck_sound cellsChecked inside

#print axioms sprintCentralVolumeCells08

end UnifiedSievePilot
