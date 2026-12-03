import SprintCentralOrdinaryLargeNormalizerGeometry
import SprintCentralOrdinaryLargeNormalizerBand01
import SprintCentralOrdinaryLargeNormalizerBand02
import SprintCentralOrdinaryLargeNormalizerBand03
import SprintCentralOrdinaryLargeNormalizerBand04
import SprintCentralOrdinaryLargeNormalizerBand05
import SprintCentralOrdinaryLargeNormalizerBand06
import SprintCentralOrdinaryLargeNormalizerBand07
import SprintCentralOrdinaryLargeNormalizerBand08
import SprintCentralOrdinaryLargeNormalizerBand09
import SprintCentralOrdinaryLargeNormalizerBand10
import SprintCentralOrdinaryLargeNormalizerBand11
import SprintCentralOrdinaryLargeNormalizerBand12
import SprintCentralOrdinaryLargeNormalizerBand13
import SprintCentralOrdinaryLargeNormalizerBand14
import ChenSections.EulerGamma

namespace UnifiedSievePilot

open Real Finset ChenSections

theorem centralOrdinary_largeSquareNormalizer :
    CentralLargeNormalizerCursor.Prices 835 52200 := by
  have initial : (⟨0, 0, 0, 0, 835⟩ : CentralLargeNormalizerCursor).Legal :=
    centralLargeNormalizerState_empty
  have band01 := centralLargeNormalizerBand01 initial
  have band02 := centralLargeNormalizerBand02 band01.1
  have band03 := centralLargeNormalizerBand03 band02.1
  have band04 := centralLargeNormalizerBand04 band03.1
  have band05 := centralLargeNormalizerBand05 band04.1
  have band06 := centralLargeNormalizerBand06 band05.1
  have band07 := centralLargeNormalizerBand07 band06.1
  have band08 := centralLargeNormalizerBand08 band07.1
  have band09 := centralLargeNormalizerBand09 band08.1
  have band10 := centralLargeNormalizerBand10 band09.1
  have band11 := centralLargeNormalizerBand11 band10.1
  have band12 := centralLargeNormalizerBand12 band11.1
  have band13 := centralLargeNormalizerBand13 band12.1
  have band14 := centralLargeNormalizerBand14 band13.1
  intro radius length left right lower geometry
  have through4893 : CentralLargeNormalizerCursor.Prices 835 4893 :=
    @centralLargeNormalizerPrices_join 835 1773 4893 band01.2 band02.2
  have through8821 : CentralLargeNormalizerCursor.Prices 835 8821 :=
    @centralLargeNormalizerPrices_join 835 4893 8821 through4893 band03.2
  have through12847 : CentralLargeNormalizerCursor.Prices 835 12847 :=
    @centralLargeNormalizerPrices_join 835 8821 12847 through8821 band04.2
  have through17043 : CentralLargeNormalizerCursor.Prices 835 17043 :=
    @centralLargeNormalizerPrices_join 835 12847 17043 through12847 band05.2
  have through21193 : CentralLargeNormalizerCursor.Prices 835 21193 :=
    @centralLargeNormalizerPrices_join 835 17043 21193 through17043 band06.2
  have through25345 : CentralLargeNormalizerCursor.Prices 835 25345 :=
    @centralLargeNormalizerPrices_join 835 21193 25345 through21193 band07.2
  have through29358 : CentralLargeNormalizerCursor.Prices 835 29358 :=
    @centralLargeNormalizerPrices_join 835 25345 29358 through25345 band08.2
  have through33232 : CentralLargeNormalizerCursor.Prices 835 33232 :=
    @centralLargeNormalizerPrices_join 835 29358 33232 through29358 band09.2
  have through37337 : CentralLargeNormalizerCursor.Prices 835 37337 :=
    @centralLargeNormalizerPrices_join 835 33232 37337 through33232 band10.2
  have through41535 : CentralLargeNormalizerCursor.Prices 835 41535 :=
    @centralLargeNormalizerPrices_join 835 37337 41535 through37337 band11.2
  have through45338 : CentralLargeNormalizerCursor.Prices 835 45338 :=
    @centralLargeNormalizerPrices_join 835 41535 45338 through41535 band12.2
  have through49401 : CentralLargeNormalizerCursor.Prices 835 49401 :=
    @centralLargeNormalizerPrices_join 835 45338 49401 through45338 band13.2
  exact centralLargeNormalizerPrices_join through49401 band14.2 left right lower geometry

/-- The actual high-mark square denominator throughout the finite radius range,
at the strengthened level 0.485655. -/
theorem centralOrdinary_largeMarkedNormalizer_of_radius {N mark : ℕ}
    (lower : 90 ≤ log (N : ℝ))
    (member : mark ∈ ordinaryPrunedHighMarkIndices N)
    (large : 835 ≤ ordinaryMarkedSquareRadius (log (N : ℝ)) mark)
    (bounded : ordinaryMarkedSquareRadius (log (N : ℝ)) mark < 52200) :
    let length := log (N : ℝ)
    (3 / 8 : ℝ) * length * (0.485655 - log (mark : ℝ) / length) /
      (2 * exp eulerMascheroniConstant * 0.73828125) ≤
    sprintChordSquareNormalizer (ordinaryMarkedSquareRadius length mark)
      (exp ((3 / 32) * length)) := by
  intro length
  let radius := ordinaryMarkedSquareRadius length mark
  let mass := sprintChordSquareNormalizer radius (exp ((3 / 32) * length))
  have positivityOfLength : 0 < length := by dsimp [length]; linarith only [lower]
  have geometry := centralOrdinary_largeNormalizerRadius lower member
  change 0 < radius ∧ CentralLargeNormalizerGeometry radius length ∧
    log radius = length / 4 - log (mark : ℝ) / 2 + log 1.46 - log length / 2 at geometry
  have certified := centralOrdinary_largeSquareNormalizer large bounded lower geometry.2.1
  change 2 * log radius + log length - 2 * log (1.46 : ℝ) - 0.014345 * length ≤ 7.0129 * mass at certified
  have positiveMass : 0 ≤ mass :=
    (sprintChordSquareNormalizer_pos ((by norm_num : (1 : ℝ) < 835).trans_le large)).le
  have coefficient : (7.0129 : ℝ) ≤ (2 * exp eulerMascheroniConstant * 0.73828125) / (3 / 8) := by
    have gamma := EulerGamma.exp_gamma_bounds.1.le
    linarith only [gamma]
  have scaled := mul_le_mul_of_nonneg_right coefficient positiveMass
  have price : (0.485655 : ℝ) * length - log (mark : ℝ) ≤
      ((2 * exp eulerMascheroniConstant * 0.73828125) / (3 / 8)) * mass := by
    linarith only [certified, geometry.2.2, scaled]
  have denominator : 0 < 2 * exp eulerMascheroniConstant * (0.73828125 : ℝ) := by positivity
  apply (div_le_iff₀ denominator).mpr
  have expanded : (3 / 8 : ℝ) * length * (0.485655 - log (mark : ℝ) / length) =
      (3 / 8) * (0.485655 * length - log (mark : ℝ)) := by field_simp [positivityOfLength.ne']
  rw [expanded]
  convert mul_le_mul_of_nonneg_left price (by norm_num : (0 : ℝ) ≤ 3 / 8) using 1
  ring

/-- The actual radius is inside that verified range on the initial central interval. -/
theorem centralOrdinary_largeMarkedNormalizer {N mark : ℕ}
    (lower : 90 ≤ log (N : ℝ)) (upper : log (N : ℝ) ≤ 108)
    (member : mark ∈ ordinaryPrunedHighMarkIndices N)
    (large : 835 ≤ ordinaryMarkedSquareRadius (log (N : ℝ)) mark) :
    let length := log (N : ℝ)
    (3 / 8 : ℝ) * length * (0.485655 - log (mark : ℝ) / length) /
      (2 * exp eulerMascheroniConstant * 0.73828125) ≤
    sprintChordSquareNormalizer (ordinaryMarkedSquareRadius length mark)
      (exp ((3 / 32) * length)) := by
  have geometry := centralOrdinary_largeNormalizerRadius lower member
  exact centralOrdinary_largeMarkedNormalizer_of_radius lower member large
    (centralOrdinary_largeNormalizerRadius_lt geometry.1 lower upper geometry.2.1)

#print axioms centralOrdinary_largeSquareNormalizer
#print axioms centralOrdinary_largeMarkedNormalizer_of_radius
#print axioms centralOrdinary_largeMarkedNormalizer

end UnifiedSievePilot
