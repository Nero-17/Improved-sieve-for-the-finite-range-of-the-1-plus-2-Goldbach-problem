import SprintCentralOrdinaryLargeNormalizerGrid

namespace UnifiedSievePilot

private def before : CentralLargeNormalizerCursor := ⟨24864, 13556, 3444123928, 5153, 25345⟩
private def after : CentralLargeNormalizerCursor := ⟨28835, 15313, 3484401925, 5953, 29358⟩

private def cells : List CentralLargeNormalizerCell := [
  ⟨25842, 10166, 13774, 3449644662, 5255⟩,
  ⟨26337, 10183, 13995, 3454755660, 5353⟩,
  ⟨26826, 10200, 14220, 3459643741, 5449⟩,
  ⟨27315, 10216, 14435, 3464463130, 5544⟩,
  ⟨27813, 10232, 14653, 3469583387, 5647⟩,
  ⟨28324, 10248, 14874, 3474746140, 5752⟩,
  ⟨28835, 10264, 15099, 3479531419, 5852⟩,
  ⟨29358, 10279, 15313, 3484401925, 5953⟩]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem gridChecked : centralLargeNormalizerGroupChecked before cells after = true := by
  decide +kernel

theorem centralLargeNormalizerBand08 (legal : (⟨24864, 13556, 3444123928, 5153, 25345⟩ : CentralLargeNormalizerCursor).Legal) :
    (⟨28835, 15313, 3484401925, 5953, 29358⟩ : CentralLargeNormalizerCursor).Legal ∧
      CentralLargeNormalizerCursor.Prices 25345 29358 :=
  @centralLargeNormalizerGroup_sound before after cells gridChecked legal

#print axioms centralLargeNormalizerBand08

end UnifiedSievePilot
