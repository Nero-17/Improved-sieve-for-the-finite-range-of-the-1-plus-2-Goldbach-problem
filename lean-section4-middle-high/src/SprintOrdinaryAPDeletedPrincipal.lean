import SprintOrdinaryAPNormalized

namespace UnifiedSievePilot

open MeasureTheory
open scoped Classical

noncomputable section

private theorem ordinaryAPRosserMass_pointwise_deletion {α : Type*} {smaller larger : α → ℝ}
    (primes : List α) (nonnegative : ∀ p ∈ primes, 0 ≤ smaller p)
    (ordered : ∀ p ∈ primes, smaller p ≤ larger p) (belowOne : ∀ p ∈ primes, larger p < 1)
    (passes : List α → α → Bool) :
    (rosserMass smaller passes primes []).1 / sieveProduct smaller primes ≤
        (rosserMass larger passes primes []).1 / sieveProduct larger primes ∧
      (rosserMass larger passes primes []).2 / sieveProduct larger primes ≤
        (rosserMass smaller passes primes []).2 / sieveProduct smaller primes := by
  let extend (density : α → ℝ) (p : α) := if p ∈ primes then density p else 0
  have extendEq (density : α → ℝ) (p : α) (member : p ∈ primes) : extend density p = density p :=
    ite_eq_left member
  have smallEq := rosser_and_sieve_density_congr passes primes (extendEq smaller)
  have largeEq := rosser_and_sieve_density_congr passes primes (extendEq larger)
  have globalNonnegative (p : α) : 0 ≤ extend smaller p := by
    by_cases member : p ∈ primes
    · rw [extendEq smaller p member]
      exact nonnegative p member
    · rw [show extend smaller p = 0 from ite_eq_right member]
  have globalOrder (p : α) : extend smaller p ≤ extend larger p := by
    by_cases member : p ∈ primes
    · rw [extendEq smaller p member, extendEq larger p member]
      exact ordered p member
    · rw [show extend smaller p = 0 from ite_eq_right member, show extend larger p = 0 from ite_eq_right member]
  have globalBelow (p : α) : extend larger p < 1 := by
    by_cases member : p ∈ primes
    · rw [extendEq larger p member]
      exact belowOne p member
    · rw [show extend larger p = 0 from ite_eq_right member]
      norm_num
  have upper := (normalizedRosserRejection_mono globalNonnegative globalOrder globalBelow passes primes []).1
  rw [← (firstRejectionDecomposition (extend smaller) passes primes []).1,
    ← (firstRejectionDecomposition (extend larger) passes primes []).1, sub_div, sub_div,
    div_self (sieveProduct_pos (fun p _ => (globalOrder p).trans_lt (globalBelow p))).ne',
    div_self (sieveProduct_pos (fun p _ => globalBelow p)).ne'] at upper
  have lower := lowerRosser_normalized_anti globalNonnegative globalOrder globalBelow passes primes []
  rw [smallEq.1, smallEq.2, largeEq.1, largeEq.2] at upper lower
  exact ⟨by linarith only [upper], lower⟩

/-- Deleting primes that divide N improves both normalized physical principal
bounds. The canonical random labels remain exactly the same. -/
theorem ordinaryAPRosser_principal_deleted_bounds (N : ℕ) (coordinates : Finset ℕ) (level : ℝ) :
    let length := Real.log (N : ℝ)
    let primes := (ordinaryPrimePrefix ⌊Real.exp ((3 / 32) * length)⌋₊).sort (· ≥ ·)
    let density (p : ℕ) := 1 / ((p : ℝ) - 1)
    let undeleted := averagedPrincipalRosser coordinates length level primes density
    ordinaryAPRosserNormalized N coordinates .upper level ≤ undeleted.1 / sieveProduct density primes ∧
      undeleted.2 / sieveProduct density primes ≤ ordinaryAPRosserNormalized N coordinates .lower level := by
  intro length primes density undeleted
  let μ := uniformLabelDraws coordinates
  let _ : IsProbabilityMeasure μ := uniformLabelDraws_probability coordinates
  let passes := physicalRosserTest coordinates length level
  have testMeasurable : ∀ word p, MeasurableSet {sample | passes sample word p = true} :=
    measurable_sampledRosserPass coordinates length level
  have small := integrable_rosserMass μ (ordinaryLocalDensity N) passes testMeasurable primes []
  have large := integrable_rosserMass μ density passes testMeasurable primes []
  have densityBounds (p : ℕ) (member : p ∈ primes) :
      0 ≤ ordinaryLocalDensity N p ∧ ordinaryLocalDensity N p ≤ density p ∧ density p < 1 := by
    have larger : 7 < p := (Finset.mem_filter.mp ((Finset.mem_sort _).mp member)).2.1
    have odd : 2 < p := by omega
    have realAbove : (2 : ℝ) < p := by exact_mod_cast odd
    have denominator : 0 < (p : ℝ) - 1 := by linarith
    have positive : 0 ≤ density p := div_nonneg zero_le_one denominator.le
    have below : density p < 1 := (div_lt_one denominator).mpr (by linarith)
    by_cases divisor : p ∣ N
    · have zero : ordinaryLocalDensity N p = 0 := by simp [ordinaryLocalDensity, divisor]
      rw [zero]
      exact ⟨le_rfl, positive, below⟩
    · have equal : ordinaryLocalDensity N p = density p := by
        simp [ordinaryLocalDensity, rootPrimeDensity, odd, divisor, density]
      rw [equal]
      exact ⟨positive, le_rfl, below⟩
  have pointwise (sample : ↥coordinates → ℝ) :=
    ordinaryAPRosserMass_pointwise_deletion primes
      (fun p present => (densityBounds p present).1) (fun p present => (densityBounds p present).2.1)
      (fun p present => (densityBounds p present).2.2) (passes sample)
  change
    (∫ sample, (rosserMass (ordinaryLocalDensity N) (passes sample) primes []).1 ∂μ) / _ ≤
        (∫ sample, (rosserMass density (passes sample) primes []).1 ∂μ) / _ ∧
      (∫ sample, (rosserMass density (passes sample) primes []).2 ∂μ) / _ ≤
        (∫ sample, (rosserMass (ordinaryLocalDensity N) (passes sample) primes []).2 ∂μ) / _
  simp_rw [← integral_div]
  exact ⟨integral_mono (small.1.div_const _) (large.1.div_const _) (fun sample => (pointwise sample).1),
    integral_mono (large.2.div_const _) (small.2.div_const _) (fun sample => (pointwise sample).2)⟩

#print axioms ordinaryAPRosser_principal_deleted_bounds

end

end UnifiedSievePilot
