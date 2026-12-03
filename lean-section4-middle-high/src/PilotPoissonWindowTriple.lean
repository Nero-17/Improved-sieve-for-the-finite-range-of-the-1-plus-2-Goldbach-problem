import PilotPoissonCharacterTriple
import PilotPoissonWindowNumbers
import PilotPoissonSpectralBridge
import SieveScore

namespace UnifiedSievePilot

open Finset MeasureTheory Real Zeta23 Zeta23.ThmE
open ChenSections.PrimitiveCharacters ChenSections.Section4Spectrum
open ChenSections.SectionFour.QuadraticMellin

noncomputable section

private theorem windowPrimeColumn_eq {f N : ℕ} (χ : DirichletCharacter ℂ f)
    (window : Window) (height : ℝ) :
    ChenSections.Section4Windows.primeColumn ((range N).filter Nat.Prime) window.ramp height χ =
      window.primeColumn χ N height := by
  unfold ChenSections.Section4Windows.primeColumn Window.primeColumn
  refine Finset.sum_congr rfl fun p _ => ?_
  unfold ChenSections.LowerSwitchedProofMellin.critical
  ring

/-- The original long-prime weight agrees with the window's rise at every
prime in the physical support of the chosen short band. -/
theorem pilotPoissonWindow_ramp_eq_physical {length : ℝ} (upperBand : Bool)
    (positive : 0 < length) (p : ℕ)
    (covered : log (p : ℝ) ≤ (pilotPoissonWindow length upperBand positive).last) :
    (pilotPoissonWindow length upperBand positive).ramp (log (p : ℝ)) =
      revisedUpperLongWeight length p := by
  rw [pilotPoissonWindow_ramp_eq upperBand positive covered]
  unfold revisedUpperLongWeight longColumnLowerRamp
  rw [show ((log (p : ℝ) / length - 31 / 96) / ((65 / 192) - (31 / 96))) =
      ((log (p : ℝ) - (31 / 96) * length) / (((65 / 192) - (31 / 96)) * length)) by
        field_simp [positive.ne']]
  let argument := (log (p : ℝ) - (31 / 96) * length) / (((65 / 192) - (31 / 96)) * length)
  change max 0 (min 1 argument) = min 1 (max 0 argument)
  by_cases nonneg : 0 ≤ argument
  · rw [max_eq_right (le_min zero_le_one nonneg), max_eq_right nonneg]
  · have nonpos : argument ≤ 0 := le_of_lt (lt_of_not_ge nonneg)
    rw [min_eq_right (nonpos.trans zero_le_one), max_eq_left nonpos, min_eq_right zero_le_one]

/-- The exact fourth-moment price with the common two-width mass factored out. -/
def pilotPoissonFactorialPrice (upperBand : Bool) (conductorLog : ℝ) : ℝ :=
  pilotPoissonSlopeCap upperBand ^ 3 *
    pilotPoissonCubicBudget
      (pilotPoissonInterceptCap upperBand / pilotPoissonSlopeCap upperBand + log 4.72 + conductorLog)
      (pilotPoissonChargeCap upperBand + pilotPoissonMassCap upperBand * conductorLog)
      (pilotPoissonMassCap upperBand)

/-- For one conductor, the actual physical switched triple with the two
original rising ramps satisfies the precise factorial spectrum bound. -/
theorem pilotPoissonWindow_numericTriple_le [ChenSections.GeneralizedRiemannHypothesis] {f N : ℕ} [NeZero f]
    (conductor : 1 < f) (squarefree : Squarefree f) (odd : Odd f) (NPositive : 0 < N)
    {length conductorLog : ℝ} (upperBand : Bool) (ordered : 46.43 ≤ length)
    (cutoff : length ≤ log (N : ℝ)) (conductorUpper : log f ≤ conductorLog)
    (shortPoints : Finset ℕ) (shortWeight : ℝ → ℝ)
    (shortPositive : ∀ p ∈ shortPoints, 0 < p)
    (shortWeightBound : ∀ p ∈ shortPoints, |shortWeight (log (p : ℝ))| ≤ 1)
    {harmonicCap pairCap : ℝ}
    (harmonic : (∑ p ∈ shortPoints, 1 / (p : ℝ)) ≤ harmonicCap)
    (spacing : ∀ m : ℕ, Odd m →
      ChenSections.SharedWindows.offDiagonal shortPoints ∅ m (fun p => 1 / sqrt (p : ℝ)) ≤ pairCap / m) :
    let window := pilotPoissonWindow length upperBand (by linarith)
    let longPoints := (range N).filter Nat.Prime
    (∑ χ ∈ primitiveFamily f, ‖characterTriple χ N length shortPoints longPoints longPoints
      shortWeight window.ramp window.ramp‖) / (f.totient : ℝ) ≤
      sqrt (N : ℝ) * (((1 + 4 / sqrt 3) / 13) * ChenSections.SharedWindows.density f *
        sqrt ((harmonicCap + pairCap *
          ∏ p ∈ f.primeFactors, (2 * (p : ℝ) - 3) / ((p : ℝ) * ((p : ℝ) - 2))) *
          pilotPoissonFactorialPrice upperBand conductorLog)) := by
  classical
  let window := pilotPoissonWindow length upperBand (by linarith)
  let longPoints := (range N).filter Nat.Prime
  have longPositive : ∀ p ∈ longPoints, 0 < p := fun p member => (Finset.mem_filter.mp member).2.pos
  apply pilotPoissonPrimitiveTriple_le squarefree odd NPositive (by linarith)
    shortPoints longPoints shortWeight window.ramp shortPositive longPositive shortWeightBound harmonic spacing
  intro χ member
  have primitive : χ.IsPrimitive := (Finset.mem_filter.mp member).2
  have columnAgreement (height : ℝ) :
      ChenSections.Section4Windows.primeColumn longPoints window.ramp height χ =
        window.primeColumn χ N height := windowPrimeColumn_eq χ window height
  simp_rw [columnAgreement]
  simpa only [pilotPoissonFactorialPrice, mul_assoc] using
    pilotPoissonWindow_numericFactorial χ conductor primitive upperBand ordered NPositive cutoff conductorUpper

/-- The same physical conductor sum priced with the certified Chernoff
buckets. This alternative uses the stronger explicit prime-power remainder. -/
theorem pilotPoissonWindow_chernoffTriple_le [ChenSections.GeneralizedRiemannHypothesis] {f N : ℕ} [NeZero f]
    (conductor : 1 < f) (squarefree : Squarefree f) (odd : Odd f) (NPositive : 0 < N)
    {length k : ℝ} (upperBand : Bool) (ordered : 46.43 ≤ length)
    (cutoff : length ≤ log (N : ℝ)) (kPos : 0 < k) (kSmall : 3 * k < 1)
    (shortPoints : Finset ℕ) (shortWeight : ℝ → ℝ)
    (shortPositive : ∀ p ∈ shortPoints, 0 < p)
    (shortWeightBound : ∀ p ∈ shortPoints, |shortWeight (log (p : ℝ))| ≤ 1)
    {harmonicCap pairCap : ℝ}
    (harmonic : (∑ p ∈ shortPoints, 1 / (p : ℝ)) ≤ harmonicCap)
    (spacing : ∀ m : ℕ, Odd m →
      ChenSections.SharedWindows.offDiagonal shortPoints ∅ m (fun p => 1 / sqrt (p : ℝ)) ≤ pairCap / m) :
    let window := pilotPoissonWindow length upperBand (by linarith)
    let longPoints := (range N).filter Nat.Prime
    (∑ χ ∈ primitiveFamily f, ‖characterTriple χ N length shortPoints longPoints longPoints
      shortWeight window.ramp window.ramp‖) / (f.totient : ℝ) ≤
      sqrt (N : ℝ) * (((1 + 4 / sqrt 3) / 13) * ChenSections.SharedWindows.density f *
        sqrt ((harmonicCap + pairCap *
          ∏ p ∈ f.primeFactors, (2 * (p : ℝ) - 3) / ((p : ℝ) * ((p : ℝ) - 2))) *
          switchedSpectralFourth k (log f) (pilotPoissonSlopeCap upperBand)
            (pilotPoissonInterceptCap upperBand) (pilotPoissonMassCap upperBand)
            (pilotPoissonChargeCap upperBand))) := by
  classical
  let window := pilotPoissonWindow length upperBand (by linarith)
  let longPoints := (range N).filter Nat.Prime
  have longPositive : ∀ p ∈ longPoints, 0 < p := fun p member => (Finset.mem_filter.mp member).2.pos
  apply pilotPoissonPrimitiveTriple_le squarefree odd NPositive (by linarith)
    shortPoints longPoints shortWeight window.ramp shortPositive longPositive shortWeightBound harmonic spacing
  intro χ member
  have primitive : χ.IsPrimitive := (Finset.mem_filter.mp member).2
  have columnAgreement (height : ℝ) :
      ChenSections.Section4Windows.primeColumn longPoints window.ramp height χ =
        window.primeColumn χ N height := windowPrimeColumn_eq χ window height
  simp_rw [columnAgreement]
  have fourth := pilotPoissonWindow_numericChernoff χ conductor primitive upperBand ordered
    NPositive cutoff kPos kSmall
  have conductorPositive : (0 : ℝ) < f := by exact_mod_cast Nat.zero_lt_of_lt conductor
  rw [pilotPoissonChernoff_eq_switchedSpectralFourth conductorPositive] at fourth
  simpa only [pilotPoissonFourthDensity_eq_r009] using fourth

#print axioms pilotPoissonWindow_numericTriple_le
#print axioms pilotPoissonWindow_chernoffTriple_le

end

end UnifiedSievePilot
