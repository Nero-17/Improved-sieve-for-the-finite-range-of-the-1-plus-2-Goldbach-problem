import SprintCentralOrdinaryEarlyPairCache
import SprintCentralOrdinaryEarlyFrozenCertificate
import Batteries.Tactic.OpenPrivate

namespace UnifiedSievePilot

open ChenSections.LowerRowProof

noncomputable section

open private centralLastMassBound from SprintCentralOrdinaryLastPrimeMass
open private centralEarlyFrozenPriceCheck centralEarlyFrozenPriceCheck_sound
  from SprintCentralOrdinaryEarlyFrozenCertificate

private def centralEarlyCachedRectangle (r : ℕ) (first second : ℕ × ℕ) :
    Bound (centralEarlyFrozenRectangle r first second) :=
  let firstStats := centralEarlyCachedPairStats first.1 first.2
  let secondStats := centralEarlyCachedPairStats second.1 second.2
  let boxes := ((centralEarlyFrozenBoxRateBound r).mul firstStats.count).mul secondStats.count
  let cubes := ((centralEarlyFrozenCubeRateBound r second.2).mul firstStats.count).mul secondStats.cube
  let harmonics := ((centralEarlyFrozenHarmonicRateBound r first.2 second.2).mul firstStats.harmonic).mul secondStats.harmonic
  (centralEarlyPairMinimum (centralEarlyPairMinimum boxes cubes) harmonics).round

private def centralEarlyCachedDiagonal (r : ℕ) (cell : ℕ × ℕ) :
    Bound (centralEarlyFrozenDiagonal r cell) :=
  let stats := centralEarlyCachedPairStats cell.1 cell.2
  let reducedCount := stats.count.sub (Bound.exact 1)
  let half := Bound.exact (1 / 2)
  let boxes := (centralEarlyFrozenBoxRateBound r).mul ((stats.count.mul reducedCount).mul half)
  let cubes := (centralEarlyFrozenCubeRateBound r cell.2).mul ((reducedCount.mul stats.cube).mul half)
  let ratio := (Bound.exact 1).sub ((Bound.exact 1).divPos stats.count)
  let harmonics := (centralEarlyFrozenHarmonicRateBound r cell.2 cell.2).mul
    ((ratio.mul (centralLateAPPow stats.harmonic 2)).mul half)
  if empty : (centralEarlyPairBlockList cell.1 cell.2).isEmpty then
    (Bound.exact 0).transport (by
      unfold centralEarlyFrozenDiagonal
      dsimp only
      rw [ite_eq_left empty, Rat.cast_zero])
  else
    (centralEarlyPairMinimum (centralEarlyPairMinimum boxes cubes) harmonics).round.transport
      (by
        unfold centralEarlyFrozenDiagonal
        dsimp only
        rw [ite_eq_right empty]
        simp only [Rat.cast_mul, Rat.cast_inv, Rat.cast_one, Rat.cast_ofNat, div_eq_mul_inv, one_mul])

private def centralEarlyCachedBox (r : ℕ) (box : (ℕ × ℕ) × (ℕ × ℕ)) :
    Bound (centralEarlyFrozenBox r box) :=
  if same : box.1 = box.2 then
    (centralEarlyCachedDiagonal r box.1).transport (by simp [centralEarlyFrozenBox, same])
  else (centralEarlyCachedRectangle r box.1 box.2).transport (by simp [centralEarlyFrozenBox, same])

private def centralEarlyCachedWeightedOld (r : ℕ) :
    Bound (centralEarlyFrozenWeightedOld r) :=
  let total := centralEarlyPairSumBound (centralEarlyCachedBox r) (centralEarlyPairBoxes (centralEarlyPairIntervals r))
  let old := (total.divPos (Bound.exact 2)).round
  (((Bound.exact 224.585).mul (centralLastMassBound r)).mul old).round.transport
    (by unfold centralEarlyFrozenWeightedOld centralEarlyFrozenOldPairs; norm_num)

def centralEarlyCachedRowCheck (row : CentralEarlyFrozenCertificateRow) : Bool :=
  centralEarlyFrozenPriceCheck (centralEarlyCachedWeightedOld row.lastPrime) row.oldTicks &&
    centralEarlyFrozenPriceCheck (centralEarlyFrozenWeightedCrossBound row.lastPrime) row.crossTicks &&
    centralEarlyFrozenPriceCheck (centralEarlyFrozenWeightedNewBound row.lastPrime) row.newTicks

theorem centralEarlyCachedRowCheck_sound {row : CentralEarlyFrozenCertificateRow}
    (checked : centralEarlyCachedRowCheck row = true) :
    centralEarlyFrozenWeightedOld row.lastPrime ≤ (row.oldTicks : ℝ) / 10^10 ∧
    centralEarlyFrozenWeightedCross row.lastPrime ≤ (row.crossTicks : ℝ) / 10^10 ∧
    centralEarlyFrozenWeightedNew row.lastPrime ≤ (row.newTicks : ℝ) / 10^10 := by
  simp only [centralEarlyCachedRowCheck, Bool.and_eq_true, and_assoc] at checked
  exact ⟨centralEarlyFrozenPriceCheck_sound checked.1,
    centralEarlyFrozenPriceCheck_sound checked.2.1,
    centralEarlyFrozenPriceCheck_sound checked.2.2⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem centralEarlyCachedFirstRow :
    centralEarlyCachedRowCheck ⟨11, 4059075, 3654642, 13610015⟩ = true := by
  decide +kernel

#print axioms centralEarlyCachedFirstRow

end
end UnifiedSievePilot
