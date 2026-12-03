import SprintCentralOrdinaryLargeNormalizerGrid

namespace UnifiedSievePilot

private def before : CentralLargeNormalizerCursor := ⟨16659, 9745, 3335674281, 3495, 17043⟩
private def after : CentralLargeNormalizerCursor := ⟨20770, 11689, 3395128448, 4326, 21193⟩

private def cells : List CentralLargeNormalizerCell := [
  ⟨17439, 9817, 9930, 3342124380, 3576⟩,
  ⟨17835, 9837, 10118, 3348059830, 3653⟩,
  ⟨18242, 9857, 10309, 3354492500, 3738⟩,
  ⟨18659, 9877, 10504, 3360531737, 3818⟩,
  ⟨19073, 9897, 10703, 3366442968, 3901⟩,
  ⟨19497, 9916, 10896, 3372878196, 3993⟩,
  ⟨19917, 9935, 11091, 3378234926, 4070⟩,
  ⟨20342, 9954, 11291, 3384215647, 4159⟩,
  ⟨20770, 9973, 11494, 3389751106, 4242⟩,
  ⟨21193, 9991, 11689, 3395128448, 4326⟩]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem gridChecked : centralLargeNormalizerGroupChecked before cells after = true := by
  decide +kernel

theorem centralLargeNormalizerBand06 (legal : (⟨16659, 9745, 3335674281, 3495, 17043⟩ : CentralLargeNormalizerCursor).Legal) :
    (⟨20770, 11689, 3395128448, 4326, 21193⟩ : CentralLargeNormalizerCursor).Legal ∧
      CentralLargeNormalizerCursor.Prices 17043 21193 :=
  @centralLargeNormalizerGroup_sound before after cells gridChecked legal

#print axioms centralLargeNormalizerBand06

end UnifiedSievePilot
