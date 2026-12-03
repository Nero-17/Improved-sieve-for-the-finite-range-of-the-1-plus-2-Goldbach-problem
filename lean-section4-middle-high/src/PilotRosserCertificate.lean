import Mathlib.Data.Nat.Prime.Basic

namespace UnifiedSievePilot

def rootPrimes (cap : ℕ) : List ℕ :=
  (List.range (cap + 1)).filter fun p => decide (7 < p ∧ p.Prime)

def rootPrimeProduct (primes : List ℕ) : ℕ :=
  (primes.map (fun p => p - 1)).prod

def rootVolumeNumerator (primes : List ℕ) : ℕ :=
  (primes.map (fun p => p - 2)).prod

structure RootCorner where
  prime : ℕ
  lower : ℕ
  upper : ℕ
  deriving Repr

/-- The integer labels have common denominator `32 * ∏ (p - 1)`.
Multiplying the complementary factors directly avoids rounding each label. -/
def rootCorners : List ℕ → ℕ → List RootCorner
  | [], _ => []
  | p :: tail, prior =>
    let numerator := 3 * prior * rootVolumeNumerator tail
    ⟨p, numerator * (p - 2), numerator * (p - 1)⟩ ::
      rootCorners tail (prior * (p - 1))

def rootCornerLabel (upper : Bool) (item : RootCorner) : ℕ :=
  if upper then item.upper else item.lower

def rootCornerPass (denominator position total label : ℕ) : Bool :=
  position % 2 == 1 || decide (40 * (total + 3 * label) < 19 * denominator)

/-- The lower root checks the even positions of a decreasing word. A branch
that skips a prime retains its factor in the common integer denominator.
A branch that includes a prime tests its label before taking descendants. -/
def rootScan (denominator : ℕ) (upper : Bool) (parity : ℕ) :
    List RootCorner → ℕ → ℕ → ℕ
  | [], length, _ => if length % 2 = parity then 1 else 0
  | item :: rest, length, total =>
    let label := rootCornerLabel upper item
    (item.prime - 1) * rootScan denominator upper parity rest length total +
      if rootCornerPass denominator (length + 1) total label then
        rootScan denominator upper parity rest (length + 1) (total + label)
      else 0

def rootEndpointMass (primes : List ℕ) (upper : Bool) (parity : ℕ) : ℕ :=
  rootScan (32 * rootPrimeProduct primes) upper parity (rootCorners primes 1).reverse 0 0

def rootLowerNumerator (primes : List ℕ) : ℕ :=
  rootEndpointMass primes true 0 - rootEndpointMass primes false 1

theorem pilotRootPrimes73 :
    rootPrimes 73 = [11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73] := by
  decide +kernel

theorem pilotRootPrimes79 :
    rootPrimes 79 = [11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79] := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem pilotRootEven73 :
    rootEndpointMass (rootPrimes 73) true 0 = 125509290222777682319769600 := by
  rw [pilotRootPrimes73]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem pilotRootOdd73 :
    rootEndpointMass (rootPrimes 73) false 1 = 68425181423498381165199360 := by
  rw [pilotRootPrimes73]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem pilotRootEven79 :
    rootEndpointMass (rootPrimes 79) true 0 = 9858111242429769779714457600 := by
  rw [pilotRootPrimes79]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem pilotRootOdd79 :
    rootEndpointMass (rootPrimes 79) false 1 = 5462668152091445053039902720 := by
  rw [pilotRootPrimes79]
  decide +kernel

/-- The fixed point root bound exceeds `0.999789` in both prime regimes.
The theorem uses cross multiplication, before conversion to real weights. -/
theorem pilotRootDensityArithmetic {cap : ℕ} (regime : cap = 73 ∨ cap = 79) :
    999789 * rootVolumeNumerator (rootPrimes cap) <
      1000000 * rootLowerNumerator (rootPrimes cap) := by
  rcases regime with rfl | rfl
  · rw [rootLowerNumerator, pilotRootEven73, pilotRootOdd73, pilotRootPrimes73]
    decide +kernel
  · rw [rootLowerNumerator, pilotRootEven79, pilotRootOdd79, pilotRootPrimes79]
    decide +kernel

#print axioms pilotRootDensityArithmetic

end UnifiedSievePilot
