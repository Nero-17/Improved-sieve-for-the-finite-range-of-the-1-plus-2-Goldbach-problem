import SprintCentralOrdinaryLargeNormalizerGrid

namespace UnifiedSievePilot

private def before : CentralLargeNormalizerCursor := ⟨48718, 23570, 3627560798, 9956, 49401⟩
private def after : CentralLargeNormalizerCursor := ⟨51561, 24702, 3643009153, 10521, 52200⟩

private def cells : List CentralLargeNormalizerCell := [
  ⟨50104, 10752, 23859, 3631465340, 10094⟩,
  ⟨50833, 10764, 24129, 3635422474, 10234⟩,
  ⟨51561, 10777, 24425, 3639410038, 10384⟩,
  ⟨52200, 10789, 24702, 3643009153, 10521⟩]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem gridChecked : centralLargeNormalizerGroupChecked before cells after = true := by
  decide +kernel

theorem centralLargeNormalizerBand14 (legal : (⟨48718, 23570, 3627560798, 9956, 49401⟩ : CentralLargeNormalizerCursor).Legal) :
    (⟨51561, 24702, 3643009153, 10521, 52200⟩ : CentralLargeNormalizerCursor).Legal ∧
      CentralLargeNormalizerCursor.Prices 49401 52200 :=
  @centralLargeNormalizerGroup_sound before after cells gridChecked legal

#print axioms centralLargeNormalizerBand14

end UnifiedSievePilot
