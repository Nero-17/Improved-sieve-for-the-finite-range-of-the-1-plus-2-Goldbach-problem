import SprintCentralOrdinaryLargeNormalizerGrid

namespace UnifiedSievePilot

private def before : CentralLargeNormalizerCursor := ⟨12526, 7702, 3258437253, 2652, 12847⟩
private def after : CentralLargeNormalizerCursor := ⟨16659, 9745, 3335674281, 3495, 17043⟩

private def cells : List CentralLargeNormalizerCell := [
  ⟨13167, 9568, 7862, 3264863876, 2714⟩,
  ⟨13492, 9590, 8026, 3271415004, 2778⟩,
  ⟨13820, 9611, 8186, 3277950208, 2844⟩,
  ⟨14157, 9633, 8356, 3284690046, 2913⟩,
  ⟨14492, 9654, 8522, 3291101708, 2982⟩,
  ⟨14832, 9674, 8684, 3297771345, 3055⟩,
  ⟨15186, 9695, 8856, 3304122682, 3123⟩,
  ⟨15549, 9716, 9032, 3310834536, 3199⟩,
  ⟨15913, 9736, 9203, 3316643814, 3265⟩,
  ⟨16280, 9757, 9386, 3322745081, 3337⟩,
  ⟨16659, 9777, 9564, 3329388955, 3417⟩,
  ⟨17043, 9797, 9745, 3335674281, 3495⟩]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem gridChecked : centralLargeNormalizerGroupChecked before cells after = true := by
  decide +kernel

theorem centralLargeNormalizerBand05 (legal : (⟨12526, 7702, 3258437253, 2652, 12847⟩ : CentralLargeNormalizerCursor).Legal) :
    (⟨16659, 9745, 3335674281, 3495, 17043⟩ : CentralLargeNormalizerCursor).Legal ∧
      CentralLargeNormalizerCursor.Prices 12847 17043 :=
  @centralLargeNormalizerGroup_sound before after cells gridChecked legal

#print axioms centralLargeNormalizerBand05

end UnifiedSievePilot
