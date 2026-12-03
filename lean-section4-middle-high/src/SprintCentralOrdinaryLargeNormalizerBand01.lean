import SprintCentralOrdinaryLargeNormalizerGrid

namespace UnifiedSievePilot

private def before : CentralLargeNormalizerCursor := ⟨0, 0, 0, 0, 835⟩
private def after : CentralLargeNormalizerCursor := ⟨1667, 4615, 2739039225, 424, 1773⟩

private def cells : List CentralLargeNormalizerCell := [
  ⟨892, 9000, 4615, 2543897271, 213⟩,
  ⟨950, 9000, 4615, 2560112668, 226⟩,
  ⟨1011, 9000, 4615, 2578312270, 241⟩,
  ⟨1078, 9000, 4615, 2596209365, 256⟩,
  ⟨1148, 9000, 4615, 2614042785, 273⟩,
  ⟨1222, 9000, 4615, 2632178776, 291⟩,
  ⟨1300, 9000, 4615, 2650019016, 310⟩,
  ⟨1381, 9000, 4615, 2667383555, 330⟩,
  ⟨1470, 9000, 4615, 2685532086, 351⟩,
  ⟨1566, 9000, 4615, 2703049266, 373⟩,
  ⟨1667, 9000, 4615, 2720752208, 397⟩,
  ⟨1773, 9000, 4615, 2739039225, 424⟩]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem gridChecked : centralLargeNormalizerGroupChecked before cells after = true := by
  decide +kernel

theorem centralLargeNormalizerBand01 (legal : (⟨0, 0, 0, 0, 835⟩ : CentralLargeNormalizerCursor).Legal) :
    (⟨1667, 4615, 2739039225, 424, 1773⟩ : CentralLargeNormalizerCursor).Legal ∧
      CentralLargeNormalizerCursor.Prices 835 1773 :=
  @centralLargeNormalizerGroup_sound before after cells gridChecked legal

#print axioms centralLargeNormalizerBand01

end UnifiedSievePilot
