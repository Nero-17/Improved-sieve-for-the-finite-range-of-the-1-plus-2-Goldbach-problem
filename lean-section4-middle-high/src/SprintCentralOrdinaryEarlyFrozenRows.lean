import SprintCentralOrdinaryEarlyFrozenRate

namespace UnifiedSievePilot

open Real ChenSections.LowerRowProof

noncomputable section

/-- Enumerate the diagonal blocks and the rectangles with increasing cutoffs. -/
def centralEarlyPairBoxes : List (ℕ × ℕ) → List ((ℕ × ℕ) × (ℕ × ℕ))
  | [] => []
  | first :: rest => (first, first) :: rest.map (first, ·) ++ centralEarlyPairBoxes rest

def centralEarlyFrozenCube (left right : ℕ) : ℝ :=
  centralEarlyPairBlockCube (centralEarlyPairBlock left right) (right : ℝ)⁻¹ ((left : ℝ) + 1)⁻¹

def centralEarlyFrozenCubeRat (left right : ℕ) : ℚ :=
  let lower := (right : ℚ)⁻¹
  let upper := ((left : ℚ) + 1)⁻¹
  (upper ^ 2 + upper * lower + lower ^ 2) * centralEarlyPairBlockHarmonicRat left right -
    ((centralEarlyPairBlockList left right).length : ℚ) * lower * upper * (lower + upper)

theorem centralEarlyFrozenCubeRat_cast (left right : ℕ) :
    (centralEarlyFrozenCubeRat left right : ℝ) = centralEarlyFrozenCube left right := by
  unfold centralEarlyFrozenCubeRat centralEarlyFrozenCube centralEarlyPairBlockCube
  push_cast
  rw [centralEarlyPairBlockHarmonicRat_cast, centralEarlyPairBlockList_card]

def centralEarlyFrozenCubeBound (left right : ℕ) : Bound (centralEarlyFrozenCube left right) :=
  (Bound.exact (centralEarlyFrozenCubeRat left right)).round.transport (centralEarlyFrozenCubeRat_cast left right)

def centralEarlyFrozenRectangle (r : ℕ) (first second : ℕ × ℕ) : ℝ :=
  min (min
    (centralEarlyFrozenBoxRate r * ((centralEarlyPairBlock first.1 first.2).card : ℝ) *
      ((centralEarlyPairBlock second.1 second.2).card : ℝ))
    (centralEarlyFrozenCubeRate r second.2 * ((centralEarlyPairBlock first.1 first.2).card : ℝ) *
      centralEarlyFrozenCube second.1 second.2))
    (centralEarlyFrozenHarmonicRate r first.2 second.2 *
      centralEarlyPairBlockHarmonic (centralEarlyPairBlock first.1 first.2) *
      centralEarlyPairBlockHarmonic (centralEarlyPairBlock second.1 second.2))

def centralEarlyFrozenDiagonal (r : ℕ) (cell : ℕ × ℕ) : ℝ :=
  let count := ((centralEarlyPairBlock cell.1 cell.2).card : ℝ)
  let harmonic := centralEarlyPairBlockHarmonic (centralEarlyPairBlock cell.1 cell.2)
  let cube := centralEarlyFrozenCube cell.1 cell.2
  if (centralEarlyPairBlockList cell.1 cell.2).isEmpty then 0 else
    min (min (centralEarlyFrozenBoxRate r * (count * (count - 1) / 2))
      (centralEarlyFrozenCubeRate r cell.2 * ((count - 1) * cube / 2)))
      (centralEarlyFrozenHarmonicRate r cell.2 cell.2 * ((1 - 1 / count) * harmonic ^ 2 / 2))

def centralEarlyFrozenRectangleBound (r : ℕ) (first second : ℕ × ℕ) :
    Bound (centralEarlyFrozenRectangle r first second) :=
  let firstCount := centralEarlyPairBlockCountBound first.1 first.2
  let secondCount := centralEarlyPairBlockCountBound second.1 second.2
  let firstHarmonic := centralEarlyPairBlockHarmonicBound first.1 first.2
  let secondHarmonic := centralEarlyPairBlockHarmonicBound second.1 second.2
  let secondCube := centralEarlyFrozenCubeBound second.1 second.2
  let boxes := ((centralEarlyFrozenBoxRateBound r).mul firstCount).mul secondCount
  let cubes := ((centralEarlyFrozenCubeRateBound r second.2).mul firstCount).mul secondCube
  let harmonics := ((centralEarlyFrozenHarmonicRateBound r first.2 second.2).mul firstHarmonic).mul secondHarmonic
  (centralEarlyPairMinimum (centralEarlyPairMinimum boxes cubes) harmonics).round

def centralEarlyFrozenDiagonalBound (r : ℕ) (cell : ℕ × ℕ) :
    Bound (centralEarlyFrozenDiagonal r cell) :=
  let count := centralEarlyPairBlockCountBound cell.1 cell.2
  let harmonic := centralEarlyPairBlockHarmonicBound cell.1 cell.2
  let cube := centralEarlyFrozenCubeBound cell.1 cell.2
  let reducedCount := count.sub (Bound.exact 1)
  let half := Bound.exact (1 / 2)
  let boxes := (centralEarlyFrozenBoxRateBound r).mul ((count.mul reducedCount).mul half)
  let cubes := (centralEarlyFrozenCubeRateBound r cell.2).mul ((reducedCount.mul cube).mul half)
  let ratio := (Bound.exact 1).sub ((Bound.exact 1).divPos count)
  let harmonics := (centralEarlyFrozenHarmonicRateBound r cell.2 cell.2).mul
    ((ratio.mul (centralLateAPPow harmonic 2)).mul half)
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

def centralEarlyFrozenBox (r : ℕ) (box : (ℕ × ℕ) × (ℕ × ℕ)) : ℝ :=
  if box.1 = box.2 then centralEarlyFrozenDiagonal r box.1
  else centralEarlyFrozenRectangle r box.1 box.2

def centralEarlyFrozenBoxBound (r : ℕ) (box : (ℕ × ℕ) × (ℕ × ℕ)) :
    Bound (centralEarlyFrozenBox r box) :=
  if same : box.1 = box.2 then
    (centralEarlyFrozenDiagonalBound r box.1).transport (by simp [centralEarlyFrozenBox, same])
  else (centralEarlyFrozenRectangleBound r box.1 box.2).transport (by simp [centralEarlyFrozenBox, same])

def centralEarlyPairSumBound {α : Type} {value : α → ℝ} (bound : ∀ t, Bound (value t)) :
    (entries : List α) → Bound ((entries.map value).sum)
  | [] => (Bound.exact 0).transport (by simp)
  | t :: rest => ((bound t).add (centralEarlyPairSumBound bound rest)).round.transport (by simp)

def centralEarlyFrozenOldPairs (r : ℕ) : ℝ :=
  ((centralEarlyPairBoxes (centralEarlyPairIntervals r)).map (centralEarlyFrozenBox r)).sum / 2

def centralEarlyFrozenOldPairsBound (r : ℕ) : Bound (centralEarlyFrozenOldPairs r) :=
  ((centralEarlyPairSumBound (centralEarlyFrozenBoxBound r) (centralEarlyPairBoxes (centralEarlyPairIntervals r))).mul
    (Bound.exact (1 / 2))).round.transport (by unfold centralEarlyFrozenOldPairs; norm_num [div_eq_mul_inv])

end
end UnifiedSievePilot
