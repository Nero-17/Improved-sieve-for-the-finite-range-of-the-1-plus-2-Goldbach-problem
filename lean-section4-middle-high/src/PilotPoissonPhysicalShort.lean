import PilotPoissonCharacterTriple
import SwitchedPhysicalAmplitude
import SwitchedPrincipalShortGate
import SwitchedShortBands

namespace UnifiedSievePilot

open Real Finset
open ChenSections.PrimitiveCharacters ChenSections.Section4Windows
open ChenSections.SectionFour.QuadraticMellin MeasureTheory

noncomputable section

/-- The collision price is common to the first short band. The second band
lies above the moving Selberg radius. -/
def pilotPoissonCollisionScale (upperBand : Bool) : ℝ :=
  if upperBand then 1 else pilotSwitchedCollisionCap

theorem pilotPoissonCollisionScale_pos (upperBand : Bool) :
    0 < pilotPoissonCollisionScale upperBand := by
  cases upperBand <;> norm_num [pilotPoissonCollisionScale, pilotSwitchedCollisionCap]

/-- The short-prime weight after extracting the band's collision price. -/
def pilotPoissonPhysicalShortAmplitude (N : ℕ) (length : ℝ) (upperBand : Bool)
    (principal : Finset ℕ) (q : ℕ) : ℝ :=
  (1 - revisedUpperLongWeight length q / 3) *
    switchedShortUnitGate N ⌊switchedRadius length⌋₊ q principal *
    switchedCollisionFactor ⌊switchedRadius length⌋₊ q / pilotPoissonCollisionScale upperBand

/-- Use a real logarithmic variable in the existing Mellin triple interface. -/
def pilotPoissonPhysicalShortWeight (N : ℕ) (length : ℝ) (upperBand : Bool)
    (principal : Finset ℕ) (u : ℝ) : ℝ :=
  pilotPoissonPhysicalShortAmplitude N length upperBand principal ⌊exp u⌋₊

theorem pilotPoissonPhysicalShortWeight_log (N : ℕ) (length : ℝ) (upperBand : Bool)
    (principal : Finset ℕ) {q : ℕ} (positive : 0 < q) :
    pilotPoissonPhysicalShortWeight N length upperBand principal (log (q : ℝ)) =
      pilotPoissonPhysicalShortAmplitude N length upperBand principal q := by
  simp [pilotPoissonPhysicalShortWeight, Real.exp_log (Nat.cast_pos.mpr positive)]

theorem pilotPoissonPhysicalShortWeight_scaled (N : ℕ) (length : ℝ) (upperBand : Bool)
    (principal : Finset ℕ) {q : ℕ} (positive : 0 < q) :
    pilotPoissonCollisionScale upperBand *
      pilotPoissonPhysicalShortWeight N length upperBand principal (log (q : ℝ)) =
      (1 - revisedUpperLongWeight length q / 3) *
        switchedShortUnitGate N ⌊switchedRadius length⌋₊ q principal *
        switchedCollisionFactor ⌊switchedRadius length⌋₊ q := by
  rw [pilotPoissonPhysicalShortWeight_log N length upperBand principal positive]
  unfold pilotPoissonPhysicalShortAmplitude
  field_simp [(pilotPoissonCollisionScale_pos upperBand).ne']

/-- Each true short weight is between zero and one on its own band. -/
theorem pilotPoissonPhysicalShortWeight_bounds {N q : ℕ} {length : ℝ}
    (upperBand : Bool) (principal : Finset ℕ) (left : 46.43 ≤ length) (right : length ≤ 46.67)
    (prime : q.Prime) (above : exp ((3 / 32 : ℝ) * length) < (q : ℝ))
    (band : if upperBand then (77 / 288 : ℝ) * length < log (q : ℝ)
      else log (q : ℝ) ≤ (77 / 288 : ℝ) * length) :
    0 ≤ pilotPoissonPhysicalShortWeight N length upperBand principal (log (q : ℝ)) ∧
      pilotPoissonPhysicalShortWeight N length upperBand principal (log (q : ℝ)) ≤ 1 := by
  rw [pilotPoissonPhysicalShortWeight_log N length upperBand principal prime.pos]
  have positive : 0 < length := by linarith
  have gate := switchedShortUnitGate_bounds N ⌊switchedRadius length⌋₊ q principal
  have capPos := pilotPoissonCollisionScale_pos upperBand
  cases upperBand
  · simp only [Bool.false_eq_true, if_false] at band
    unfold pilotPoissonPhysicalShortAmplitude
    rw [switchedFirstBand_nodeduction positive prime band, one_mul]
    have control := pilotSwitched_collision_control left right prime above
    have collisionNonneg : 0 ≤ switchedCollisionFactor ⌊switchedRadius length⌋₊ q := control.2.2.1
    have collisionBound : switchedCollisionFactor ⌊switchedRadius length⌋₊ q ≤
        pilotPoissonCollisionScale false := control.2.2.2
    refine ⟨div_nonneg (mul_nonneg gate.1 collisionNonneg) capPos.le, (div_le_one capPos).2 ?_⟩
    exact (mul_le_of_le_one_left collisionNonneg gate.2).trans collisionBound
  · simp only [if_true] at band
    have bandAbove : exp ((77 / 288 : ℝ) * length) ≤ (q : ℝ) :=
      (Real.le_log_iff_exp_le (Nat.cast_pos.mpr prime.pos)).1 band.le
    have collision := pilotSwitched_collision_free_upperBand positive bandAbove
    have weightNonneg : 0 ≤ 1 - revisedUpperLongWeight length q / 3 := by
      linarith only [revisedUpperLongWeight_le_one length q]
    have weightBound : 1 - revisedUpperLongWeight length q / 3 ≤ 1 := by
      linarith only [revisedUpperLongWeight_nonneg length q]
    unfold pilotPoissonPhysicalShortAmplitude
    rw [collision]
    simpa [pilotPoissonCollisionScale] using
      (show 0 ≤ (1 - revisedUpperLongWeight length q / 3) *
          switchedShortUnitGate N ⌊switchedRadius length⌋₊ q principal ∧
        (1 - revisedUpperLongWeight length q / 3) *
          switchedShortUnitGate N ⌊switchedRadius length⌋₊ q principal ≤ 1 from
        ⟨mul_nonneg weightNonneg gate.1, (mul_le_of_le_one_left gate.1 weightBound).trans gate.2⟩)

/-- Insert the actual normalized short weight into the verified primitive
Mellin triple estimate for either physical band. -/
theorem pilotPoissonPrimitivePhysicalTriple_le {f N : ℕ} [NeZero f]
    (squarefree : Squarefree f) (odd : Odd f) (NPositive : 0 < N)
    {length : ℝ} (left : 46.43 ≤ length) (right : length ≤ 46.67)
    (upperBand : Bool) (principal shortPoints longPoints : Finset ℕ) (longWeight : ℝ → ℝ)
    (shortSupport : ∀ p ∈ shortPoints, p.Prime ∧ exp ((3 / 32 : ℝ) * length) < (p : ℝ) ∧
      (if upperBand then (77 / 288 : ℝ) * length < log (p : ℝ)
       else log (p : ℝ) ≤ (77 / 288 : ℝ) * length))
    (longPositive : ∀ p ∈ longPoints, 0 < p)
    {harmonicCap pairCap fourthPrice : ℝ}
    (harmonic : (∑ p ∈ shortPoints, 1 / (p : ℝ)) ≤ harmonicCap)
    (spacing : ∀ m : ℕ, Odd m →
      ChenSections.SharedWindows.offDiagonal shortPoints ∅ m (fun p => 1 / sqrt (p : ℝ)) ≤ pairCap / m)
    (longBound : ∀ χ ∈ primitiveFamily f,
      Integrable (fun y => pilotPoissonFourthDensity y * ‖primeColumn longPoints longWeight y χ‖ ^ 4) ∧
      (∫ y : ℝ, pilotPoissonFourthDensity y * ‖primeColumn longPoints longWeight y χ‖ ^ 4) ≤
        ((1 + 4 / sqrt 3) / 13) * fourthPrice) :
    (∑ χ ∈ primitiveFamily f, ‖characterTriple χ N length shortPoints longPoints longPoints
      (pilotPoissonPhysicalShortWeight N length upperBand principal) longWeight longWeight‖) /
        (f.totient : ℝ) ≤ sqrt (N : ℝ) * (((1 + 4 / sqrt 3) / 13) *
          ChenSections.SharedWindows.density f *
          sqrt ((harmonicCap + pairCap *
            ∏ p ∈ f.primeFactors, (2 * (p : ℝ) - 3) / ((p : ℝ) * ((p : ℝ) - 2))) * fourthPrice)) := by
  apply pilotPoissonPrimitiveTriple_le squarefree odd NPositive (by linarith)
    shortPoints longPoints (pilotPoissonPhysicalShortWeight N length upperBand principal) longWeight
    (fun p member => (shortSupport p member).1.pos) longPositive _ harmonic spacing longBound
  intro p member
  obtain ⟨prime, above, band⟩ := shortSupport p member
  obtain ⟨nonneg, bound⟩ := pilotPoissonPhysicalShortWeight_bounds upperBand principal left right
    prime above band
  rwa [abs_of_nonneg nonneg]

#print axioms pilotPoissonPhysicalShortWeight_scaled
#print axioms pilotPoissonPhysicalShortWeight_bounds
#print axioms pilotPoissonPrimitivePhysicalTriple_le

end

end UnifiedSievePilot
