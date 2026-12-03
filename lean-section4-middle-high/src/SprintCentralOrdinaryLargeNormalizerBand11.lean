import SprintCentralOrdinaryLargeNormalizerGrid

namespace UnifiedSievePilot

private def before : CentralLargeNormalizerCursor := ⟨36740, 18698, 3550472878, 7546, 37337⟩
private def after : CentralLargeNormalizerCursor := ⟨40912, 20421, 3579702644, 8382, 41535⟩

private def cells : List CentralLargeNormalizerCell := [
  ⟨37926, 10506, 18945, 3554608495, 7660⟩,
  ⟨38506, 10520, 19195, 3558581070, 7771⟩,
  ⟨39096, 10533, 19431, 3562988490, 7896⟩,
  ⟨39686, 10546, 19669, 3567016173, 8011⟩,
  ⟨40290, 10560, 19929, 3571156090, 8129⟩,
  ⟨40912, 10573, 20173, 3575444118, 8253⟩,
  ⟨41535, 10586, 20421, 3579702644, 8382⟩]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem gridChecked : centralLargeNormalizerGroupChecked before cells after = true := by
  decide +kernel

theorem centralLargeNormalizerBand11 (legal : (⟨36740, 18698, 3550472878, 7546, 37337⟩ : CentralLargeNormalizerCursor).Legal) :
    (⟨40912, 20421, 3579702644, 8382, 41535⟩ : CentralLargeNormalizerCursor).Legal ∧
      CentralLargeNormalizerCursor.Prices 37337 41535 :=
  @centralLargeNormalizerGroup_sound before after cells gridChecked legal

#print axioms centralLargeNormalizerBand11

end UnifiedSievePilot
