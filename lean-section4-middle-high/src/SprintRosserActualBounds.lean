import SprintRosserActualGap

namespace UnifiedSievePilot

noncomputable section

/-- The fully active ordinary principal bounds, for the actual cutoff and
the actual random label in each prime coordinate. -/
theorem averagedPrincipalRosser_ordinary_physical_bounds {number : ℕ}
    (positive : 0 < number) (lengthPositive : 0 < Real.log (number : ℝ)) (capacity : ℝ)
    (aboveHead : (7 : ℝ) < Real.exp ((3 / 32 : ℝ) * Real.log (number : ℝ))) :
    let length := Real.log (number : ℝ)
    let cutoff := Real.exp ((3 / 32 : ℝ) * length)
    let coordinates := ordinaryPrimePrefix ⌊cutoff⌋₊
    let primes := coordinates.sort (· ≥ ·)
    let density (p : ℕ) : ℝ := 1 / ((p : ℝ) - 1)
    let product := sieveProduct density primes
    let floor := ordinaryPrimeVolumeBefore cutoff / (5 / 16 : ℝ)
    1 - (continuousFirstRejectionMass false (capacity / ((3 / 32 : ℝ) * length)) floor 1).toReal ≤
      (averagedPrincipalRosser coordinates length capacity primes density).2 / product ∧
    (averagedPrincipalRosser coordinates length capacity primes density).1 / product ≤
      1 + (continuousFirstRejectionMass true (capacity / ((3 / 32 : ℝ) * length)) floor 1).toReal := by
  intro length cutoff coordinates primes density product floor
  have floorEq : floor = product := by
    have exactVolume := ordinaryPrimeVolumeBefore_integer_cutoff positive aboveHead
    dsimp only at exactVolume
    change ordinaryPrimeVolumeBefore cutoff / (5 / 16 : ℝ) = sieveProduct density primes
    rw [exactVolume]
    change (5 / 16 : ℝ) * (∏ p ∈ coordinates, (1 - density p)) / (5 / 16) = sieveProduct density primes
    rw [ordinarySieveProduct_sort density coordinates]
    ring
  have densityLess (p : ℕ) (member : p ∈ primes) : density p < 1 := by
    have above : (2 : ℝ) < p := by
      exact_mod_cast (show 2 < p from (by decide : (2 : ℕ) ≤ 7).trans_lt
        (Finset.mem_filter.mp ((Finset.mem_sort _).mp member)).2.1)
    have denominator : 0 < (p : ℝ) - 1 := by linarith only [above]
    exact (div_lt_one denominator).mpr (by linarith only [above])
  obtain ⟨upper, lower⟩ := averagedPrincipalRejection_ordinary_physical_bounds positive lengthPositive capacity
  rw [floorEq]
  exact averagedPrincipal_bounds_of_rejection coordinates length capacity primes density densityLess _ _ upper lower

#print axioms averagedPrincipalRosser_ordinary_physical_bounds

end

end UnifiedSievePilot
