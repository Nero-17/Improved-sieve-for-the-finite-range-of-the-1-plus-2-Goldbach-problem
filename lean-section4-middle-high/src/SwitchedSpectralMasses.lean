import Mathlib.Data.Nat.Factors
import SwitchedSpectralTable

namespace UnifiedSievePilot

private def unit : ℕ := 10 ^ 12

/-- The eighth-dyadic upper coordinate is zero on the unit band. -/
def switchedDyadicBand (n : ℕ) : ℕ :=
  if n = 1 then 0 else (n ^ 8).log2 + 1

theorem switchedDyadicBand_power (n : ℕ) : n ^ 8 ≤ 2 ^ switchedDyadicBand n := by
  by_cases unit : n = 1
  · simp [switchedDyadicBand, unit]
  · simpa only [switchedDyadicBand, if_neg unit] using (Nat.lt_log2_self (n := n ^ 8)).le

private structure BandTotal where
  least : ℕ
  radial : ℕ
  diagonal : ℕ
  diagonalSpaced : ℕ
  count : ℕ
  countSpaced : ℕ
deriving Inhabited

private def roundUpDivide (value divisor : ℕ) : ℕ := (value + divisor - 1) / divisor

private def bands (radius : ℕ) : List (ℕ × BandTotal) := Id.run do
  let mut totals := Array.replicate ((switchedDyadicBand radius) + 1) (none : Option BandTotal)
  for n in [1 : radius + 1] do
    let factors := n.primeFactorsList
    if factors.all (fun p => decide (11 ≤ p)) && decide factors.Nodup then
      let (radial, diagonal, spaced) := factors.foldr (fun p (radial, diagonal, spaced) =>
        (roundUpDivide radial (p - 2), roundUpDivide (diagonal * (p - 3)) (p - 2),
          roundUpDivide (spaced * (2 * p - 3)) (p * (p - 2)))) (unit, unit, unit)
      let index := switchedDyadicBand n
      let old := (totals[index]!).getD ⟨n, 0, 0, 0, 0, 0⟩
      totals := totals.set! index (some ⟨old.least, old.radial + radial, old.diagonal + diagonal,
        old.diagonalSpaced + diagonal * spaced, old.count + 1, old.countSpaced + spaced⟩)
  return totals.toList.zipIdx.filterMap (fun (total, index) => total.map (index, ·))

private def headSelections : List (List ℕ) := [[], [3], [5], [7], [3, 5], [3, 7], [5, 7], [3, 5, 7]]

/-- The positive convolution of the common-principal, common-primitive and
two exclusive Selberg indices, using the lower endpoints of the four bands.
Mass and spacing mass use denominators `10^24` and `10^72`, respectively. -/
def switchedComputedSpectralMasses (radius : ℕ) : List (ℕ × ℕ × ℕ) := Id.run do
  let grouped := bands radius
  let endCore := 3 * switchedDyadicBand radius + 1
  let mut core := Array.replicate endCore (0, 0)
  for (_, r) in grouped do
    for (jIndex, j) in grouped do
      let limit := radius / (r.least * j.least)
      if limit ≠ 0 then
        let allowed := grouped.takeWhile (fun (_, group) => group.least ≤ limit)
        for (uIndex, u) in allowed do
          for (vIndex, v) in allowed do
            let index := jIndex + uIndex + vIndex
            let (mass, spacedMass) := core[index]!
            core := core.set! index (mass + r.radial * j.diagonal * u.count * v.count,
              spacedMass + r.radial * j.diagonalSpaced * u.countSpaced * v.countSpaced)
  let mut combined := Array.replicate (endCore + switchedDyadicBand 105) (0, 0)
  for factors in headSelections do
    let headIndex := switchedDyadicBand factors.prod
    let headSpacing := roundUpDivide (unit * (factors.map (2 * · - 3)).prod)
      ((factors.map (fun p => p * (p - 2))).prod)
    for index in [:endCore] do
      let (mass, spacedMass) := core[index]!
      let index := headIndex + index
      if index ≠ 0 && mass ≠ 0 then
        let (prior, spacedPrior) := combined[index]!
        combined := combined.set! index (prior + mass, spacedPrior + spacedMass * headSpacing)
  return combined.toList.zipIdx.filterMap (fun ((mass, spacedMass), index) =>
    if mass = 0 then none else some (index, mass, spacedMass))

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem switchedComputedSpectralMasses_matchesTable :
    switchedComputedSpectralMasses 730 = switchedSpectralTable.map
      (fun row => (row.bucket, row.mass, row.spacedMass)) := by
  decide +kernel

#print axioms switchedComputedSpectralMasses_matchesTable

end UnifiedSievePilot
