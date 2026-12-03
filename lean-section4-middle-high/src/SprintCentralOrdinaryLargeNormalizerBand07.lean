import SprintCentralOrdinaryLargeNormalizerGrid

namespace UnifiedSievePilot

private def before : CentralLargeNormalizerCursor := ⟨20770, 11689, 3395128448, 4326, 21193⟩
private def after : CentralLargeNormalizerCursor := ⟨24864, 13556, 3444123928, 5153, 25345⟩

private def cells : List CentralLargeNormalizerCell := [
  ⟨21622, 10009, 11888, 3400634205, 4412⟩,
  ⟨22061, 10026, 12079, 3406106892, 4498⟩,
  ⟨22513, 10044, 12285, 3411775513, 4589⟩,
  ⟨22964, 10062, 12494, 3417130621, 4679⟩,
  ⟨23428, 10079, 12695, 3422652952, 4771⟩,
  ⟨23898, 10097, 12911, 3428060398, 4864⟩,
  ⟨24377, 10114, 13118, 3433463774, 4958⟩,
  ⟨24864, 10132, 13342, 3438813431, 5053⟩,
  ⟨25345, 10149, 13556, 3444123928, 5153⟩]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem gridChecked : centralLargeNormalizerGroupChecked before cells after = true := by
  decide +kernel

theorem centralLargeNormalizerBand07 (legal : (⟨20770, 11689, 3395128448, 4326, 21193⟩ : CentralLargeNormalizerCursor).Legal) :
    (⟨24864, 13556, 3444123928, 5153, 25345⟩ : CentralLargeNormalizerCursor).Legal ∧
      CentralLargeNormalizerCursor.Prices 21193 25345 :=
  @centralLargeNormalizerGroup_sound before after cells gridChecked legal

#print axioms centralLargeNormalizerBand07

end UnifiedSievePilot
