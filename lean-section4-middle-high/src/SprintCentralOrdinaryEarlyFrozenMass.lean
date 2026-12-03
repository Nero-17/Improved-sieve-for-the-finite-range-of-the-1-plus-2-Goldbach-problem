import SprintCentralOrdinaryEarlyFrozenRows
import Batteries.Tactic.OpenPrivate

namespace UnifiedSievePilot

open Real ChenSections.LowerRowProof

noncomputable section

open private centralLastMassBound from SprintCentralOrdinaryLastPrimeMass

def centralEarlyFrozenCrossBlock (r : ℕ) (cell : ℕ × ℕ) : ℝ :=
  min (((centralEarlyPairBlock cell.1 cell.2).card : ℝ) *
    exp (centralLastPrimeMaxCharge r : ℝ) / 4603^2)
    (centralEarlyPairBlockHarmonic (centralEarlyPairBlock cell.1 cell.2))

def centralEarlyFrozenCrossBlockBound (r : ℕ) (cell : ℕ × ℕ) :
    Bound (centralEarlyFrozenCrossBlock r cell) :=
  let count := centralEarlyPairBlockCountBound cell.1 cell.2
  let chargeExp := centralLateAPExp (Bound.exact (centralLastPrimeMaxCharge r)).round
  let cube := ((count.mul chargeExp).divPos (Bound.exact (4603^2))).round
  (centralEarlyPairMinimum cube (centralEarlyPairBlockHarmonicBound cell.1 cell.2)).round.transport
    (by unfold centralEarlyFrozenCrossBlock; simp only [Rat.cast_pow, Rat.cast_ofNat])

def centralEarlyFrozenWeightedOld (r : ℕ) : ℝ :=
  224.585 * centralLastPrimeAveragedMass r * centralEarlyFrozenOldPairs r

def centralEarlyFrozenWeightedCross (r : ℕ) : ℝ :=
  224.585 * centralLastPrimeAveragedMass r *
    (((centralEarlyPairIntervals r).map (centralEarlyFrozenCrossBlock r)).sum /
      (2 * (centralEarlyFrozenThreshold r : ℝ)))

def centralEarlyFrozenWeightedNew (r : ℕ) : ℝ :=
  224.585 * centralLastPrimeAveragedMass r *
    (min 1 (exp (centralLastPrimeMaxCharge r : ℝ) / 4603) /
      (4 * (centralEarlyFrozenThreshold r : ℝ)))

def centralEarlyFrozenWeightedOldBound (r : ℕ) :
    Bound (centralEarlyFrozenWeightedOld r) :=
  (((Bound.exact 224.585).mul (centralLastMassBound r)).mul
    (centralEarlyFrozenOldPairsBound r)).round.transport (by unfold centralEarlyFrozenWeightedOld; norm_num)

def centralEarlyFrozenWeightedCrossBound (r : ℕ) :
    Bound (centralEarlyFrozenWeightedCross r) :=
  let threshold := (Bound.exact 2).mul (Bound.exact (centralEarlyFrozenThreshold r)).round
  let cross := (centralEarlyPairSumBound (centralEarlyFrozenCrossBlockBound r) (centralEarlyPairIntervals r)).divPos threshold
  (((Bound.exact 224.585).mul (centralLastMassBound r)).mul cross).round.transport
    (by unfold centralEarlyFrozenWeightedCross; norm_num)

def centralEarlyFrozenWeightedNewBound (r : ℕ) :
    Bound (centralEarlyFrozenWeightedNew r) :=
  let threshold := (Bound.exact 4).mul (Bound.exact (centralEarlyFrozenThreshold r)).round
  let chargeExp := centralLateAPExp (Bound.exact (centralLastPrimeMaxCharge r)).round
  let raw := (centralEarlyPairMinimum (Bound.exact 1) (chargeExp.divPos (Bound.exact 4603))).divPos threshold
  (((Bound.exact 224.585).mul (centralLastMassBound r)).mul raw).round.transport
    (by unfold centralEarlyFrozenWeightedNew; norm_num)

end
end UnifiedSievePilot
