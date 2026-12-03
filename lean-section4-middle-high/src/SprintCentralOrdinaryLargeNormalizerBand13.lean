import SprintCentralOrdinaryLargeNormalizerGrid

namespace UnifiedSievePilot

private def before : CentralLargeNormalizerCursor := ⟨44684, 21970, 3603692525, 9135, 45338⟩
private def after : CentralLargeNormalizerCursor := ⟨48718, 23570, 3627560798, 9956, 49401⟩

private def cells : List CentralLargeNormalizerCell := [
  ⟨46000, 10676, 22219, 3607747649, 9269⟩,
  ⟨46667, 10689, 22491, 3611777053, 9405⟩,
  ⟨47344, 10702, 22767, 3615870718, 9545⟩,
  ⟨48023, 10714, 23024, 3619813005, 9682⟩,
  ⟨48718, 10727, 23307, 3623760255, 9818⟩,
  ⟨49401, 10739, 23570, 3627560798, 9956⟩]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem gridChecked : centralLargeNormalizerGroupChecked before cells after = true := by
  decide +kernel

theorem centralLargeNormalizerBand13 (legal : (⟨44684, 21970, 3603692525, 9135, 45338⟩ : CentralLargeNormalizerCursor).Legal) :
    (⟨48718, 23570, 3627560798, 9956, 49401⟩ : CentralLargeNormalizerCursor).Legal ∧
      CentralLargeNormalizerCursor.Prices 45338 49401 :=
  @centralLargeNormalizerGroup_sound before after cells gridChecked legal

#print axioms centralLargeNormalizerBand13

end UnifiedSievePilot
