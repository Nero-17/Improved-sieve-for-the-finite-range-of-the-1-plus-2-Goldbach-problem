import SprintCentralOrdinaryLargeNormalizerGrid

namespace UnifiedSievePilot

private def before : CentralLargeNormalizerCursor := ⟨4618, 4615, 3027551226, 1170, 4893⟩
private def after : CentralLargeNormalizerCursor := ⟨8576, 5631, 3156387364, 1845, 8821⟩

private def cells : List CentralLargeNormalizerCell := [
  ⟨5182, 9000, 4615, 3038051540, 1211⟩,
  ⟨5475, 9000, 4615, 3046720584, 1246⟩,
  ⟨5767, 9000, 4615, 3056118732, 1287⟩,
  ⟨6050, 9000, 4615, 3064851799, 1327⟩,
  ⟨6315, 9000, 4615, 3072919958, 1367⟩,
  ⟨6564, 9000, 4615, 3079817964, 1401⟩,
  ⟨6790, 9000, 4615, 3086721362, 1438⟩,
  ⟨6997, 9006, 4642, 3092975211, 1472⟩,
  ⟨7207, 9032, 4756, 3100308685, 1510⟩,
  ⟨7420, 9058, 4873, 3108561936, 1556⟩,
  ⟨7638, 9084, 4994, 3116827419, 1603⟩,
  ⟨7869, 9110, 5117, 3125323271, 1651⟩,
  ⟨8104, 9136, 5243, 3133354348, 1699⟩,
  ⟨8336, 9162, 5373, 3140450183, 1743⟩,
  ⟨8576, 9187, 5500, 3148293235, 1792⟩,
  ⟨8821, 9212, 5631, 3156387364, 1845⟩]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem gridChecked : centralLargeNormalizerGroupChecked before cells after = true := by
  decide +kernel

theorem centralLargeNormalizerBand03 (legal : (⟨4618, 4615, 3027551226, 1170, 4893⟩ : CentralLargeNormalizerCursor).Legal) :
    (⟨8576, 5631, 3156387364, 1845, 8821⟩ : CentralLargeNormalizerCursor).Legal ∧
      CentralLargeNormalizerCursor.Prices 4893 8821 :=
  @centralLargeNormalizerGroup_sound before after cells gridChecked legal

#print axioms centralLargeNormalizerBand03

end UnifiedSievePilot
