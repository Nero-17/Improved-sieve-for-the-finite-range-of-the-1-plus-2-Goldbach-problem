import SprintCentralOrdinaryLargeNormalizerGrid

namespace UnifiedSievePilot

private def before : CentralLargeNormalizerCursor := ⟨28835, 15313, 3484401925, 5953, 29358⟩
private def after : CentralLargeNormalizerCursor := ⟨32675, 16977, 3518388396, 6725, 33232⟩

private def cells : List CentralLargeNormalizerCell := [
  ⟨29890, 10295, 15545, 3489391824, 6060⟩,
  ⟨30440, 10311, 15780, 3494621261, 6174⟩,
  ⟨30995, 10327, 16018, 3499718251, 6289⟩,
  ⟨31559, 10343, 16260, 3504661751, 6401⟩,
  ⟨32120, 10359, 16506, 3509281812, 6508⟩,
  ⟨32675, 10374, 16740, 3514011845, 6622⟩,
  ⟨33232, 10389, 16977, 3518388396, 6725⟩]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem gridChecked : centralLargeNormalizerGroupChecked before cells after = true := by
  decide +kernel

theorem centralLargeNormalizerBand09 (legal : (⟨28835, 15313, 3484401925, 5953, 29358⟩ : CentralLargeNormalizerCursor).Legal) :
    (⟨32675, 16977, 3518388396, 6725, 33232⟩ : CentralLargeNormalizerCursor).Legal ∧
      CentralLargeNormalizerCursor.Prices 29358 33232 :=
  @centralLargeNormalizerGroup_sound before after cells gridChecked legal

#print axioms centralLargeNormalizerBand09

end UnifiedSievePilot
