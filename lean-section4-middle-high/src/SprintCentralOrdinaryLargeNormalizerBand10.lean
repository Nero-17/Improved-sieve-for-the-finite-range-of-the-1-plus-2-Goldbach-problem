import SprintCentralOrdinaryLargeNormalizerGrid

namespace UnifiedSievePilot

private def before : CentralLargeNormalizerCursor := ⟨32675, 16977, 3518388396, 6725, 33232⟩
private def after : CentralLargeNormalizerCursor := ⟨36740, 18698, 3550472878, 7546, 37337⟩

private def cells : List CentralLargeNormalizerCell := [
  ⟨33800, 10404, 17217, 3523071327, 6838⟩,
  ⟨34373, 10419, 17461, 3527590153, 6949⟩,
  ⟨34958, 10434, 17708, 3532330858, 7068⟩,
  ⟨35540, 10448, 17942, 3536853374, 7185⟩,
  ⟨36133, 10463, 18196, 3541422332, 7303⟩,
  ⟨36740, 10477, 18437, 3546224313, 7430⟩,
  ⟨37337, 10492, 18698, 3550472878, 7546⟩]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem gridChecked : centralLargeNormalizerGroupChecked before cells after = true := by
  decide +kernel

theorem centralLargeNormalizerBand10 (legal : (⟨32675, 16977, 3518388396, 6725, 33232⟩ : CentralLargeNormalizerCursor).Legal) :
    (⟨36740, 18698, 3550472878, 7546, 37337⟩ : CentralLargeNormalizerCursor).Legal ∧
      CentralLargeNormalizerCursor.Prices 33232 37337 :=
  @centralLargeNormalizerGroup_sound before after cells gridChecked legal

#print axioms centralLargeNormalizerBand10

end UnifiedSievePilot
