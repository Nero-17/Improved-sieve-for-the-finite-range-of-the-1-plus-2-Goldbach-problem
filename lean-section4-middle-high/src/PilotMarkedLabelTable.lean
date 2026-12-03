import PilotRosserCertificateSound

namespace UnifiedSievePilot

def markedLabelScale : ℕ := 10 ^ 10

private def markedSlabNumerator (item : RootCorner) : ℕ :=
  markedLabelScale * item.lower * (16 * (item.prime - 1))

private def markedSlabDenominator (denominator : ℕ) (item : RootCorner) (step : ℕ) : ℕ :=
  denominator * (16 * (item.prime - 1) - step)

def markedSlabLower (denominator : ℕ) (item : RootCorner) (step : ℕ) : ℕ :=
  markedSlabNumerator item / markedSlabDenominator denominator item step

def markedSlabUpper (denominator : ℕ) (item : RootCorner) (step : ℕ) : ℕ :=
  let numerator := markedSlabNumerator item
  let divisor := markedSlabDenominator denominator item step
  numerator / divisor + if numerator % divisor = 0 then 0 else 1

private theorem markedSlabCeil_cross_mul {numerator denominator : ℕ}
    (positive : 0 < denominator) :
    numerator ≤ (numerator / denominator + if numerator % denominator = 0 then 0 else 1) * denominator := by
  have split := Nat.div_add_mod numerator denominator
  rw [Nat.mul_comm denominator] at split
  by_cases divisible : numerator % denominator = 0
  · simp [divisible] at split ⊢
    exact split.ge
  · have remainder := Nat.mod_lt numerator positive
    simp only [if_neg divisible, Nat.add_mul, Nat.one_mul]
    omega

/-- The integer floor and ceiling used by the marked table enclose the
physical label at the rational grid point, before any Rosser test. -/
theorem markedSlab_rounds_physical_label (denominator : ℕ) (item : RootCorner) (step : ℕ)
    (denominatorPositive : 0 < denominator) (large : 2 < item.prime) (bounded : step ≤ 16) :
    let label := ((item.lower : ℝ) / denominator) / (1 - ((step : ℝ) / 16) / ((item.prime : ℝ) - 1))
    (markedSlabLower denominator item step : ℝ) ≤ markedLabelScale * label ∧
      markedLabelScale * label ≤ (markedSlabUpper denominator item step : ℝ) := by
  dsimp only
  let numerator := markedSlabNumerator item
  let divisor := markedSlabDenominator denominator item step
  have gridPositive : step < 16 * (item.prime - 1) := by omega
  have divisorPositive : 0 < divisor := Nat.mul_pos denominatorPositive (Nat.sub_pos_of_lt gridPositive)
  have divisorPositiveReal : (0 : ℝ) < divisor := by exact_mod_cast divisorPositive
  have denominatorNe : (denominator : ℝ) ≠ 0 := by exact_mod_cast denominatorPositive.ne'
  have primeLarge : (2 : ℝ) < item.prime := by exact_mod_cast large
  have primeNe : (item.prime : ℝ) - 1 ≠ 0 := by linarith
  have pivot : (0 : ℝ) < 16 * ((item.prime : ℝ) - 1) - step := by
    have cross : (step : ℝ) < (↑(16 * (item.prime - 1)) : ℝ) := by exact_mod_cast gridPositive
    simpa only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (show 1 ≤ item.prime by omega),
      Nat.cast_one, sub_pos] using cross
  have normalized : (markedLabelScale : ℝ) *
      (((item.lower : ℝ) / denominator) / (1 - ((step : ℝ) / 16) / ((item.prime : ℝ) - 1))) =
      (numerator : ℝ) / divisor := by
    have cell : 1 - (step : ℝ) / 16 / ((item.prime : ℝ) - 1) =
        (16 * ((item.prime : ℝ) - 1) - step) / (16 * ((item.prime : ℝ) - 1)) := by
      field_simp [primeNe]
      <;> ring
    rw [cell]
    simp only [numerator, divisor, markedSlabNumerator, markedSlabDenominator, Nat.cast_mul,
      Nat.cast_sub gridPositive.le, Nat.cast_sub (show 1 ≤ item.prime by omega), Nat.cast_one, Nat.cast_ofNat]
    field_simp [primeNe, denominatorNe, pivot.ne']
    <;> ring
  rw [normalized]
  constructor
  · apply (le_div_iff₀ divisorPositiveReal).mpr
    change (↑(numerator / divisor) : ℝ) * (divisor : ℝ) ≤ (numerator : ℝ)
    exact_mod_cast Nat.div_mul_le_self numerator divisor
  · apply (div_le_iff₀ divisorPositiveReal).mpr
    exact_mod_cast markedSlabCeil_cross_mul (numerator := numerator) divisorPositive

def markedSupportGate (denominator : ℕ) (upper roundUp : Bool) (stratum : ℕ) :
    List RootCorner → ℕ → ℕ → ℕ → ℕ → ℕ
  | [], _, _, _, gate => gate
  | item :: rest, depth, total, fullGate, narrowGate =>
    let testHere := ((depth + 1) % 2 == 1) == upper
    let endpoint := if roundUp then markedSlabUpper denominator item (stratum + 1)
      else markedSlabLower denominator item stratum
    let oldEndpoint := if roundUp then markedSlabUpper denominator item 16 else markedSlabLower denominator item 0
    let envelope := if testHere then max fullGate (total + 3 * endpoint) else narrowGate
    let wide := if testHere then max fullGate (total + 3 * oldEndpoint) else fullGate
    markedSupportGate denominator upper roundUp stratum rest (depth + 1) (total + oldEndpoint) wide envelope

#print axioms markedSlab_rounds_physical_label

end UnifiedSievePilot
