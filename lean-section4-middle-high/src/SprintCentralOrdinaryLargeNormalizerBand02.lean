import SprintCentralOrdinaryLargeNormalizerGrid

namespace UnifiedSievePilot

private def before : CentralLargeNormalizerCursor := ⟨1667, 4615, 2739039225, 424, 1773⟩
private def after : CentralLargeNormalizerCursor := ⟨4618, 4615, 3027551226, 1170, 4893⟩

private def cells : List CentralLargeNormalizerCell := [
  ⟨1890, 9000, 4615, 2757275704, 451⟩,
  ⟨2011, 9000, 4615, 2774107330, 479⟩,
  ⟨2140, 9000, 4615, 2792439343, 511⟩,
  ⟨2272, 9000, 4615, 2808285659, 541⟩,
  ⟨2416, 9000, 4615, 2826046172, 575⟩,
  ⟨2564, 9000, 4615, 2842360193, 610⟩,
  ⟨2721, 9000, 4615, 2859987922, 649⟩,
  ⟨2887, 9000, 4615, 2877325356, 690⟩,
  ⟨3065, 9000, 4615, 2893985760, 731⟩,
  ⟨3252, 9000, 4615, 2910882671, 776⟩,
  ⟨3450, 9000, 4615, 2927978864, 824⟩,
  ⟨3662, 9000, 4615, 2945470896, 876⟩,
  ⟨3885, 9000, 4615, 2962118159, 929⟩,
  ⟨4116, 9000, 4615, 2977682253, 982⟩,
  ⟨4358, 9000, 4615, 2993883890, 1040⟩,
  ⟨4618, 9000, 4615, 3011259134, 1105⟩,
  ⟨4893, 9000, 4615, 3027551226, 1170⟩]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem gridChecked : centralLargeNormalizerGroupChecked before cells after = true := by
  decide +kernel

theorem centralLargeNormalizerBand02 (legal : (⟨1667, 4615, 2739039225, 424, 1773⟩ : CentralLargeNormalizerCursor).Legal) :
    (⟨4618, 4615, 3027551226, 1170, 4893⟩ : CentralLargeNormalizerCursor).Legal ∧
      CentralLargeNormalizerCursor.Prices 1773 4893 :=
  @centralLargeNormalizerGroup_sound before after cells gridChecked legal

#print axioms centralLargeNormalizerBand02

end UnifiedSievePilot
