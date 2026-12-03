import RosserAverage
import RosserMissingPrimes

namespace UnifiedSievePilot

open MeasureTheory

noncomputable section

/-- The test applied by the manuscript's Rosser polynomial to a physical draw. -/
def physicalRosserTest (coordinates : Finset ℕ) (length level : ℝ)
    (sample : ↥coordinates → ℝ) : List ℕ → ℕ → Bool :=
  actualLabelPass (ordinaryPhysicalLabel length (sieveSample coordinates sample)) level

/-- The true principal polynomial in the independent uniform coordinates. -/
def averagedPrincipalRosser (coordinates : Finset ℕ) (length level : ℝ)
    (primes : List ℕ) (density : ℕ → ℝ) : ℝ × ℝ :=
  (∫ sample, (rosserMass density (physicalRosserTest coordinates length level sample)
      primes []).1 ∂uniformLabelDraws coordinates,
   ∫ sample, (rosserMass density (physicalRosserTest coordinates length level sample)
      primes []).2 ∂uniformLabelDraws coordinates)

/-- The expectation of the positive first-rejection charges in the actual labels. -/
def averagedPrincipalRejection (coordinates : Finset ℕ) (length level : ℝ)
    (primes : List ℕ) (density : ℕ → ℝ) : ℝ × ℝ :=
  (∫ sample, (rejectedMass density (physicalRosserTest coordinates length level sample)
      primes []).1 ∂uniformLabelDraws coordinates,
   ∫ sample, (rejectedMass density (physicalRosserTest coordinates length level sample)
      primes []).2 ∂uniformLabelDraws coordinates)

/-- The averaged principal upper mass exceeds the survival product by the
actual odd rejection mass. The averaged lower mass loses the actual even
rejection mass. No endpoint approximation is used. -/
theorem averagedPrincipal_firstRejection (coordinates : Finset ℕ) (length level : ℝ)
    (primes : List ℕ) (density : ℕ → ℝ) :
    (averagedPrincipalRosser coordinates length level primes density).1 -
        sieveProduct density primes =
      (averagedPrincipalRejection coordinates length level primes density).1 ∧
    sieveProduct density primes -
        (averagedPrincipalRosser coordinates length level primes density).2 =
      (averagedPrincipalRejection coordinates length level primes density).2 := by
  let μ := uniformLabelDraws coordinates
  let _ : IsProbabilityMeasure μ := uniformLabelDraws_probability coordinates
  let passes := physicalRosserTest coordinates length level
  have hPass : ∀ w p, MeasurableSet {x | passes x w p = true} :=
    measurable_sampledRosserPass coordinates length level
  obtain ⟨integrableUpper, integrableLower⟩ :=
    integrable_rosserMass μ density passes hPass primes []
  change ((∫ x, (rosserMass density (passes x) primes []).1 ∂μ) -
      sieveProduct density primes =
        (∫ x, (rejectedMass density (passes x) primes []).1 ∂μ)) ∧
    (sieveProduct density primes - (∫ x, (rosserMass density (passes x) primes []).2 ∂μ) =
        (∫ x, (rejectedMass density (passes x) primes []).2 ∂μ))
  have upperEquality :
      (∫ x, ((rosserMass density (passes x) primes []).1 - sieveProduct density primes) ∂μ) =
        ∫ x, (rejectedMass density (passes x) primes []).1 ∂μ := by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x =>
      (firstRejectionDecomposition density (passes x) primes []).1
  have lowerEquality :
      (∫ x, (sieveProduct density primes - (rosserMass density (passes x) primes []).2) ∂μ) =
        ∫ x, (rejectedMass density (passes x) primes []).2 ∂μ := by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x =>
      (firstRejectionDecomposition density (passes x) primes []).2
  rw [integral_sub integrableUpper (integrable_const _), integral_const, Measure.real, measure_univ,
    ENNReal.toReal_one, one_smul] at upperEquality
  rw [integral_sub (integrable_const _) integrableLower, integral_const, Measure.real, measure_univ,
    ENNReal.toReal_one, one_smul] at lowerEquality
  exact ⟨upperEquality, lowerEquality⟩

/-- The pointwise majorants for the actual normalized rejection expectations
yield bounds for the actual normalized lower and upper principal masses. -/
theorem averagedPrincipal_bounds_of_rejection (coordinates : Finset ℕ) (length level : ℝ)
    (primes : List ℕ) (density : ℕ → ℝ)
    (densityBelowOne : ∀ p ∈ primes, density p < 1) (oddBound evenBound : ℝ)
    (odd : (averagedPrincipalRejection coordinates length level primes density).1 /
      sieveProduct density primes ≤ oddBound)
    (even : (averagedPrincipalRejection coordinates length level primes density).2 /
      sieveProduct density primes ≤ evenBound) :
    1 - evenBound ≤ (averagedPrincipalRosser coordinates length level primes density).2 /
      sieveProduct density primes ∧
    (averagedPrincipalRosser coordinates length level primes density).1 /
      sieveProduct density primes ≤ 1 + oddBound := by
  have productPositive : 0 < sieveProduct density primes := sieveProduct_pos densityBelowOne
  obtain ⟨oddExact, evenExact⟩ :=
    averagedPrincipal_firstRejection coordinates length level primes density
  rw [← oddExact, sub_div, div_self productPositive.ne'] at odd
  rw [← evenExact, sub_div, div_self productPositive.ne'] at even
  exact ⟨by linarith only [even], by linarith only [odd]⟩

#print axioms averagedPrincipal_firstRejection
#print axioms averagedPrincipal_bounds_of_rejection

end

end UnifiedSievePilot
