import SprintCentralIntegralKernel
import OrdinaryHighLedger

namespace UnifiedSievePilot.SprintCentralIntegral

open scoped BigOperators

def markEndpointRational (cutoff : ℚ) (mesh capacity : ℕ) : ℚ :=
  max (3 / 32) (min (21 / 80) (19 / 40 - (3 / 32) * cutoff * (capacity : ℚ) / (mesh : ℚ)))

def markCubicRational (cutoff : ℚ) (mesh capacity : ℕ) : ℚ :=
  let left := markEndpointRational cutoff mesh (capacity + 1)
  let right := markEndpointRational cutoff mesh capacity
  let ratio := (right - left) / left
  (ratio - ratio ^ 2 / 2 + ratio ^ 3 / 3) / 2

def markCubicTicks (cutoff : ℚ) (mesh capacity unit : ℕ) : ℕ :=
  ordinaryHighPriceRound unit (markCubicRational cutoff mesh capacity)

def endpoint (row : Fin 6) : ℕ := ![105, 120, 140, 165, 200, 285] row

def endpointRootBound (row : Fin 6) : ℕ :=
  ![240611969, 224638785, 206058308, 182372883, 155469454, 116419768] row

def endpointExteriorBound (row : Fin 6) : ℕ :=
  ![9390049819664641521627, 8722560015674853328699, 7895816901006359559092,
    6988787623022353985610, 5991920296483084755444, 4450774978088510558781] row

def endpointPrincipalLower (row : Fin 6) : ℕ := ![424013, 421535, 419130, 417187, 415352, 412488] row

def endpointHeight (row : Fin 6) : ℕ := ![534, 610, 712, 839, 1016, 1448] row

def endpointRootCapacity (row : Fin 6) : ℕ := ![2702, 3088, 3602, 4246, 5147, 7334] row

def endpointFirstCapacity (row : Fin 6) : ℕ := ![1208, 1381, 1611, 1899, 2302, 3281] row

def endpointCellCount (row : Fin 6) : ℕ := ![961, 1098, 1281, 1510, 1830, 2606] row

def endpointCutoff (row : Fin 6) : ℚ := 126 / (5 * (endpoint row : ℚ))

def endpointExteriorTicks (data : NaturalBounds) (row : Fin 6) : ℕ :=
  ∑ index ∈ Finset.range (endpointCellCount row),
    data.extra (endpointHeight row) (endpointFirstCapacity row + index) *
      markCubicTicks (endpointCutoff row) 128 (endpointFirstCapacity row + index) (10 ^ 12)

end UnifiedSievePilot.SprintCentralIntegral
