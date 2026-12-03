import SprintCentralOrdinaryEarlyRankFive
import SprintCentralOrdinaryEarlyNormalization
import Batteries.Tactic.OpenPrivate

namespace UnifiedSievePilot

open Real ChenSections.LowerRowProof

noncomputable section

open private centralLastMassBound from SprintCentralOrdinaryLastPrimeMass

def centralEarlySmallRanksAtPrime (r : ℕ) : ℝ :=
  let residual : ℚ := centralEarlyTestedSlope * 90 - centralLastPrimeMaxCharge r
  let cutoffPrice := centralEarlyPrimeDensityPrice (centralEarlyFrozenCutoff : ℝ)
  224.585 * centralLastPrimeAveragedMass r *
    (exp ((-residual / 2 : ℚ) : ℝ) +
      exp (((3 * centralEarlyFrozenCutoff - residual : ℚ) : ℝ)) * cutoffPrice ^ 3 / 6 +
      exp (-4) * centralEarlyPrimeDensityPrice (centralEarlyFrozenThreshold r : ℝ) *
        cutoffPrice ^ 2 / 4)

def centralEarlySmallRanks : ℝ := ∑ r ∈ tailLastPrimeFinite, centralEarlySmallRanksAtPrime r

def centralEarlySmallRanksAtPrimeBound (r : ℕ) : Bound (centralEarlySmallRanksAtPrime r) :=
  let residual := centralEarlyTestedSlope * 90 - centralLastPrimeMaxCharge r
  let cutoffPrice := centralEarlyPrimeDensityPriceBound (Bound.exact centralEarlyFrozenCutoff)
  let squareRoot := centralLateAPExp (Bound.exact (-residual / 2)).round
  let complete := ((centralLateAPExp (Bound.exact (3 * centralEarlyFrozenCutoff - residual)).round).mul
    (centralLateAPPow cutoffPrice 3)).divPos (Bound.exact 6)
  let below := (((centralLateAPExp (Bound.exact (-4))).mul
    (centralEarlyPrimeDensityPriceBound (Bound.exact (centralEarlyFrozenThreshold r)))).mul
    (centralLateAPPow cutoffPrice 2)).divPos (Bound.exact 4)
  let mass := (Bound.exact 224.585).mul (centralLastMassBound r)
  (mass.mul ((squareRoot.add complete).add below)).round.transport (by
    unfold centralEarlySmallRanksAtPrime
    simp only [Rat.cast_ofScientific, Rat.cast_ofNat, Rat.cast_neg] <;> rfl)

private def centralEarlySmallRanksBound : Bound centralEarlySmallRanks :=
  (centralEarlyPairSumBound centralEarlySmallRanksAtPrimeBound centralEarlyFrozenPrimes).transport
    (centralEarlyFrozenPrimes_sum _)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem centralEarlySmallRanks_le : centralEarlySmallRanks ≤ 0.0000092 := by
  have ready : centralEarlySmallRanksBound.valid = true ∧ centralEarlySmallRanksBound.hi ≤ 0.0000092 := by
    decide +kernel
  have compared := (centralEarlySmallRanksBound.sound ready.1).2
  exact compared.trans (by
    simpa only [Rat.cast_ofScientific] using (Rat.cast_le (K := ℝ)).mpr ready.2)

/-- The elementary remainder at the left endpoint of the early interval. -/
def centralEarlyResidualAnchor : ℝ :=
  15 * (centralEarlyFrozenCutoff : ℝ) / 0.7397 *
    (centralEarlyConductorDiscount 90 + 4 * (50 / 193) + 0.6575) *
    (64 * exp (-225 / 8) + exp (-45) + exp (-171 / 8)) +
  48 * (centralEarlyFrozenCutoff : ℝ) / 0.7397 *
    ((3 * 90^2 + 30 * 90 + 50) * exp (((centralEarlyTestedSlope - 1) * 90 : ℚ) : ℝ) +
      (90 / 4) * exp (((centralEarlyTestedSlope + 65 / 192 - 1) * 90 : ℚ) : ℝ)) +
  40 * (centralEarlyFrozenCutoff : ℝ) * 90 / 0.7397 * exp (-90)

private def centralEarlyResidualAnchorBound : Bound centralEarlyResidualAnchor :=
  let discount := (Bound.exact (0.600001 + (50 / 193) * centralEarlyTestedSlope * 90)).add
    ((Bound.exact (50 / (193 * 2))).mul (centralEarlyNaturalLog 105))
  let first := ((Bound.exact 64).mul (centralLateAPExp (Bound.exact (-225 / 8)))).add
    (centralLateAPExp (Bound.exact (-45)))
  let first := first.add (centralLateAPExp (Bound.exact (-171 / 8)))
  let first := (((Bound.exact (15 * centralEarlyFrozenCutoff / 0.7397)).mul discount).mul first).round
  let remaining := ((Bound.exact (3 * 90^2 + 30 * 90 + 50)).mul
    (centralLateAPExp (Bound.exact ((centralEarlyTestedSlope - 1) * 90)))).add
    ((Bound.exact (90 / 4)).mul (centralLateAPExp (Bound.exact ((centralEarlyTestedSlope + 65 / 192 - 1) * 90))))
  let second := ((Bound.exact (48 * centralEarlyFrozenCutoff / 0.7397)).mul remaining).round
  let third := ((Bound.exact (40 * centralEarlyFrozenCutoff * 90 / 0.7397)).mul
    (centralLateAPExp (Bound.exact (-90)))).round
  ((first.add second).add third).round.transport (by
    unfold centralEarlyResidualAnchor centralEarlyConductorDiscount
    push_cast
    ring)

theorem centralEarlyResidualAnchor_le : centralEarlyResidualAnchor ≤ 0.000746 := by
  have ready : centralEarlyResidualAnchorBound.valid = true ∧
      centralEarlyResidualAnchorBound.hi ≤ 0.000746 := by decide +kernel
  have compared := (centralEarlyResidualAnchorBound.sound ready.1).2
  exact compared.trans (by
    simpa only [Rat.cast_ofScientific] using (Rat.cast_le (K := ℝ)).mpr ready.2)

#print axioms centralEarlySmallRanks_le
#print axioms centralEarlyResidualAnchor_le

end
end UnifiedSievePilot
