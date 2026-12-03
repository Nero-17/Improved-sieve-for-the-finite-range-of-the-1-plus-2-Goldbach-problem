import OrdinaryDirectedExp
import OrdinaryDirectedLog
import PilotRosserCertificate
import Mathlib.Data.Rat.Floor

namespace UnifiedSievePilot

/-- The integer data for one high-marked band. The coefficient support is a
prefix of the small-prime list. Reciprocal and logarithm ticks are directed. -/
structure OrdinaryHighBand where
  first : ℕ
  last : ℕ
  count : ℕ
  reciprocalTicks : ℕ
  inverseLowerTicks : ℕ
  inverseUpperTicks : ℕ
  firstLogLowerTicks : ℕ
  lastLogUpperTicks : ℕ
  possiblePrimeCap : ℕ
  definitePrimeCap : ℕ

def ordinaryHighBandScale : ℚ := 10 ^ 16

def ordinaryHighReciprocalScale : ℚ := 10 ^ 14

def ordinaryHighPriceScale : ℚ := 10 ^ 13

private def ordinaryHighGeneratorPrimes : List ℕ := [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53]

def ordinaryHighPriceRound (scale value : ℚ) : ℕ := (⌈scale * value⌉ : ℤ).toNat

theorem ordinaryHighPriceRound_sound {scale : ℚ} (scalePositive : 0 < scale) (value : ℚ) :
    value ≤ (ordinaryHighPriceRound scale value : ℚ) / scale := by
  apply (le_div_iff₀ scalePositive).2
  rw [mul_comm value scale]
  have bound : scale * value ≤ (⌈scale * value⌉ : ℚ) := Int.le_ceil _
  apply bound.trans
  unfold ordinaryHighPriceRound
  have integerBound : ⌈scale * value⌉ ≤ ((⌈scale * value⌉ : ℤ).toNat : ℤ) := by omega
  exact_mod_cast integerBound

def ordinaryHighLogUpper (prime : ℕ) : ℚ :=
  (ordinaryHighPriceRound ordinaryHighBandScale (ordinaryRationalLog prime prime.log2 16).2 : ℚ) /
    ordinaryHighBandScale

theorem ordinaryHighLogUpper_sound (prime : ℕ) (scaleFits : 2 ^ prime.log2 ≤ prime) :
    Real.log (prime : ℝ) ≤ (ordinaryHighLogUpper prime : ℝ) := by
  apply (ordinaryRationalLog_sound scaleFits 16).2.trans
  unfold ordinaryHighLogUpper
  have bound := ordinaryHighPriceRound_sound (scale := ordinaryHighBandScale) (by unfold ordinaryHighBandScale; positivity)
    (ordinaryRationalLog prime prime.log2 16).2
  have casted : ((ordinaryRationalLog prime prime.log2 16).2 : ℝ) ≤
      (((ordinaryHighPriceRound ordinaryHighBandScale (ordinaryRationalLog prime prime.log2 16).2 : ℚ) /
        ordinaryHighBandScale : ℚ) : ℝ) := by exact_mod_cast bound
  exact casted

def ordinaryHighVolume (cap : ℕ) : ℚ :=
  (5 / 16 : ℚ) * (rootVolumeNumerator (rootPrimes cap) : ℚ) / (rootPrimeProduct (rootPrimes cap) : ℚ)

def ordinaryHighErrorNormalization (cap : ℕ) : ℚ :=
  let positiveExp := (ordinaryRationalExp (4643 / 200) 32 20).1
  let upper := 6 / (ordinaryHighVolume cap * positiveExp)
  (ordinaryHighPriceRound (10 ^ 25) upper : ℚ) / (10 ^ 25)

def ordinaryHighBandPrice (volume errorNormalization : ℚ) (band : OrdinaryHighBand) : ℚ × ℚ :=
  let inverseLower := (band.inverseLowerTicks : ℚ) / ordinaryHighBandScale
  let inverseUpper := (band.inverseUpperTicks : ℚ) / ordinaryHighBandScale
  let constantLower := 1 - inverseUpper
  let constantUpper := 1 - inverseLower
  let primes := ordinaryHighGeneratorPrimes.filter (fun p => p ≤ band.possiblePrimeCap)
  let weightLower := fun p : ℕ => if p ≤ band.definitePrimeCap then (1 : ℚ) / ((p : ℚ) - 2) - inverseUpper else 0
  let weightUpper := fun p : ℕ => (1 : ℚ) / ((p : ℚ) - 2) - inverseLower
  let denominator := (constantLower + (primes.map weightLower).sum) ^ (2 : ℕ)
  let principal := constantUpper ^ (2 : ℕ) + (primes.map (fun (p : ℕ) => ((p : ℚ) - 2) * weightUpper p ^ (2 : ℕ))).sum
  let spectrum := primes.foldl (fun (acc : ℚ × ℚ × ℚ × ℚ) p =>
    let logPrime := ordinaryHighLogUpper p
    let localCharge := ((p : ℚ) - 2) * (2 * constantUpper * weightUpper p - ((p : ℚ) - 3) * weightLower p ^ (2 : ℕ))
    let cross := ((p : ℚ) - 2) * weightUpper p
    (acc.1 + localCharge + 2 * cross * acc.2.2.1,
      acc.2.1 + localCharge * logPrime + 2 * cross * (logPrime * acc.2.2.1 + acc.2.2.2),
      acc.2.2.1 + cross,
      acc.2.2.2 + cross * logPrime)) (principal, 0, 0, 0)
  let firstLog := (band.firstLogLowerTicks : ℚ) / ordinaryHighBandScale
  let lastLog := (band.lastLogUpperTicks : ℚ) / ordinaryHighBandScale
  let ramp := min 1 (((65 / 192 : ℚ) * (4667 / 100) - firstLog) / ((65 / 192 - 31 / 96) * (4667 / 100)))
  let feeScale := ramp / (2 * denominator)
  let harmonic := (band.reciprocalTicks : ℚ) / ordinaryHighReciprocalScale
  (feeScale * (3 / 8) * principal * harmonic / volume,
    errorNormalization * feeScale * (3 / 2) * (50 / 193) * band.count *
      (spectrum.1 * (lastLog + ordinaryHighLogUpper 15 / 2) + spectrum.2.1))

def ordinaryHighPriceTotals (cap : ℕ) (bands : List OrdinaryHighBand) : ℕ × ℕ :=
  let volume := ordinaryHighVolume cap
  let errorNormalization := ordinaryHighErrorNormalization cap
  bands.foldl (fun totals band =>
    let price := ordinaryHighBandPrice volume errorNormalization band
    (totals.1 + ordinaryHighPriceRound ordinaryHighPriceScale price.1,
      totals.2 + ordinaryHighPriceRound ordinaryHighPriceScale price.2)) (0, 0)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem ordinaryPilotHighMark_startFloor :
    ⌊Real.exp ((21 / 80 : ℝ) * (4643 / 100 : ℝ))⌋₊ = 196393 := by
  have computed := ordinaryRationalExp_natFloor
    (argument := (21 / 80 : ℚ) * (4643 / 100)) (scale := 16) (terms := 20) (index := 196393)
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  push_cast at computed
  exact computed

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem ordinaryPilotHighMark_stopFloor :
    ⌊Real.exp ((65 / 192 : ℝ) * (4667 / 100 : ℝ))⌋₊ = 7273437 := by
  have computed := ordinaryRationalExp_natFloor
    (argument := (65 / 192 : ℚ) * (4667 / 100)) (scale := 16) (terms := 20) (index := 7273437)
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  push_cast at computed
  exact computed

#print axioms ordinaryPilotHighMark_startFloor
#print axioms ordinaryPilotHighMark_stopFloor

end UnifiedSievePilot
