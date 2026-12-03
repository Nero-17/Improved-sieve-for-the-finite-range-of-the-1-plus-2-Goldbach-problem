import SprintCentralOrdinaryLargeNormalizerGrid

namespace UnifiedSievePilot

private def before : CentralLargeNormalizerCursor := ⟨40912, 20421, 3579702644, 8382, 41535⟩
private def after : CentralLargeNormalizerCursor := ⟨44684, 21970, 3603692525, 9135, 45338⟩

private def cells : List CentralLargeNormalizerCell := [
  ⟨42152, 10600, 20690, 3583674106, 8504⟩,
  ⟨42769, 10612, 20925, 3587557960, 8623⟩,
  ⟨43400, 10625, 21181, 3591427701, 8740⟩,
  ⟨44035, 10638, 21441, 3595616766, 8875⟩,
  ⟨44684, 10651, 21704, 3599700193, 9005⟩,
  ⟨45338, 10664, 21970, 3603692525, 9135⟩]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem gridChecked : centralLargeNormalizerGroupChecked before cells after = true := by
  decide +kernel

theorem centralLargeNormalizerBand12 (legal : (⟨40912, 20421, 3579702644, 8382, 41535⟩ : CentralLargeNormalizerCursor).Legal) :
    (⟨44684, 21970, 3603692525, 9135, 45338⟩ : CentralLargeNormalizerCursor).Legal ∧
      CentralLargeNormalizerCursor.Prices 41535 45338 :=
  @centralLargeNormalizerGroup_sound before after cells gridChecked legal

#print axioms centralLargeNormalizerBand12

end UnifiedSievePilot
