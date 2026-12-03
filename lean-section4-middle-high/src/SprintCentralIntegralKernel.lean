import Std

namespace UnifiedSievePilot.SprintCentralIntegral

def ceilDivide (numerator denominator : Nat) : Nat :=
  (numerator + denominator - 1) / denominator

def clippedThirdNumerator (height capacity : Nat) : Nat :=
  max (3 * (height - 1)) (min (3 * height) capacity)

/-- A row contains the two parity enclosures and the additional tested mass. -/
structure NaturalBounds where
  untested : Nat → Nat → Nat
  tested : Nat → Nat → Nat
  extra : Nat → Nat → Nat

def gridCellChecked (mesh unit : Nat) (data : NaturalBounds) (height capacity : Nat) : Bool :=
  let lowerHeight := height - 1
  let lowerCapacity := capacity - height
  let stop := clippedThirdNumerator height capacity
  let extraStop := clippedThirdNumerator height (capacity + 1)
  let untestedPrior := data.untested lowerHeight capacity
  let testedPrior := data.tested lowerHeight capacity
  let extraPrior := data.extra lowerHeight capacity
  let untestedContinuation := data.untested height lowerCapacity
  let testedContinuation := data.tested height lowerCapacity
  let untestedIncrement := ceilDivide testedContinuation lowerHeight
  let testedIncrement :=
    if capacity < height then ceilDivide (mesh * unit) (lowerHeight * height)
    else ceilDivide ((stop - 3 * lowerHeight) * untestedContinuation) (3 * lowerHeight) +
      ceilDivide ((3 * height - stop) * mesh * unit) (stop * height)
  let extraIncrement := ceilDivide ((extraStop - 3 * lowerHeight) * untestedContinuation) (3 * lowerHeight)
  (decide (untestedPrior + untestedIncrement ≤ data.untested height capacity) &&
    decide (testedPrior + testedIncrement ≤ data.tested height capacity)) &&
    decide (extraPrior + extraIncrement ≤ data.extra height capacity)

/-- Verify independent rectangular batches by exact natural-number computation. -/
def gridBlockChecked (mesh unit : Nat) (data : NaturalBounds)
    (firstHeight heightCount firstCapacity capacityCount : Nat) : Bool :=
  (List.range heightCount).all fun height =>
    (List.range capacityCount).all fun capacity =>
      gridCellChecked mesh unit data (firstHeight + height) (firstCapacity + capacity)

end UnifiedSievePilot.SprintCentralIntegral
