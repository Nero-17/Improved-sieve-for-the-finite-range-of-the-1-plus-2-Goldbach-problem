import SprintCentralOrdinaryLargeNormalizerGrid

namespace UnifiedSievePilot

private def before : CentralLargeNormalizerCursor := ⟨8576, 5631, 3156387364, 1845, 8821⟩
private def after : CentralLargeNormalizerCursor := ⟨12526, 7702, 3258437253, 2652, 12847⟩

private def cells : List CentralLargeNormalizerCell := [
  ⟨9077, 9237, 5764, 3164231672, 1896⟩,
  ⟨9343, 9262, 5901, 3172218935, 1950⟩,
  ⟨9606, 9288, 6047, 3179344114, 2001⟩,
  ⟨9873, 9312, 6184, 3186479671, 2052⟩,
  ⟨10149, 9336, 6325, 3194122078, 2108⟩,
  ⟨10433, 9361, 6475, 3201875258, 2167⟩,
  ⟨10719, 9385, 6622, 3209001905, 2223⟩,
  ⟨11009, 9409, 6773, 3216135749, 2280⟩,
  ⟨11304, 9432, 6921, 3223654594, 2343⟩,
  ⟨11606, 9456, 7078, 3231077536, 2406⟩,
  ⟨11912, 9479, 7233, 3238258378, 2469⟩,
  ⟨12216, 9502, 7390, 3244815279, 2528⟩,
  ⟨12526, 9524, 7544, 3251641157, 2590⟩,
  ⟨12847, 9546, 7702, 3258437253, 2652⟩]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem gridChecked : centralLargeNormalizerGroupChecked before cells after = true := by
  decide +kernel

theorem centralLargeNormalizerBand04 (legal : (⟨8576, 5631, 3156387364, 1845, 8821⟩ : CentralLargeNormalizerCursor).Legal) :
    (⟨12526, 7702, 3258437253, 2652, 12847⟩ : CentralLargeNormalizerCursor).Legal ∧
      CentralLargeNormalizerCursor.Prices 8821 12847 :=
  @centralLargeNormalizerGroup_sound before after cells gridChecked legal

#print axioms centralLargeNormalizerBand04

end UnifiedSievePilot
