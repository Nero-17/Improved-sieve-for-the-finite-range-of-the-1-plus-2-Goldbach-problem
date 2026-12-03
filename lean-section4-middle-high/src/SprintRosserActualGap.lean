import SprintRosserFinitePhysical
import SprintRosserPhysicalNormalization
import SprintRosserActualPrincipal
import SprintRosserAverage

namespace UnifiedSievePilot

open MeasureTheory

noncomputable section

/-- Domination of both actual averaged ordinary rejection gaps by the
geometric masses, at the exact lower endpoint of the physical prime cells. -/
theorem averagedPrincipalRejection_ordinary_physical_bounds {number : ℕ}
    (positive : 0 < number) (lengthPositive : 0 < Real.log (number : ℝ)) (capacity : ℝ) :
    let length := Real.log (number : ℝ)
    let cutoff := Real.exp ((3 / 32 : ℝ) * length)
    let coordinates := ordinaryPrimePrefix ⌊cutoff⌋₊
    let primes := coordinates.sort (· ≥ ·)
    let density (p : ℕ) : ℝ := 1 / ((p : ℝ) - 1)
    let product := sieveProduct density primes
    (averagedPrincipalRejection coordinates length capacity primes density).1 / product ≤
      (continuousFirstRejectionMass true (capacity / ((3 / 32 : ℝ) * length)) product 1).toReal ∧
    (averagedPrincipalRejection coordinates length capacity primes density).2 / product ≤
      (continuousFirstRejectionMass false (capacity / ((3 / 32 : ℝ) * length)) product 1).toReal := by
  intro length cutoff coordinates primes density product
  have sortedWeak : primes.Pairwise (· ≥ ·) := Finset.pairwise_sort _ _
  have distinct : primes.Pairwise (· ≠ ·) := Finset.sort_nodup _ _
  have sorted : primes.Pairwise (· > ·) :=
    (List.pairwise_and_iff.mpr ⟨sortedWeak, distinct⟩).imp
      (fun h => lt_of_le_of_ne h.1 h.2.symm)
  have sameCoordinates : primes.toFinset = coordinates := by simp [primes]
  have densityBounds (p : ℕ) (member : p ∈ primes) : 0 < density p ∧ density p < 1 := by
    have above : (2 : ℝ) < p := by
      exact_mod_cast (show 2 < p from (by decide : (2 : ℕ) ≤ 7).trans_lt
        (Finset.mem_filter.mp ((Finset.mem_sort _).mp member)).2.1)
    have denominator : 0 < (p : ℝ) - 1 := by linarith only [above]
    exact ⟨one_div_pos.mpr denominator, (div_lt_one denominator).mpr (by linarith only [above])⟩
  have productPositive : 0 < product := sieveProduct_pos (fun p member => (densityBounds p member).2)
  let floor := ((3 / 32 : ℝ) * length) * product
  have floorPositive : 0 < floor := mul_pos (mul_pos (by norm_num) lengthPositive) productPositive
  let labels := rosserUnitFloorLabels density primes coordinates
  have gapAt (sample : ↥coordinates → ℝ) :
      normalizedRosserFixedGap density (ordinaryPhysicalLabel length (sieveSample coordinates sample))
        capacity primes =
      normalizedRosserFixedGap density (labels sample) (capacity / floor) primes := by
    have capacityEq : floor * (capacity / floor) = capacity := by
      field_simp [floorPositive.ne']
    calc
      _ = normalizedRosserFixedGap density (fun p => floor * labels sample p) (floor * (capacity / floor))
          primes := by
        rw [capacityEq]
        apply normalizedRosserFixedGap_congr
        intro p member
        have scaled := ordinaryPhysicalLabel_div_floor positive lengthPositive (sieveSample coordinates sample)
          p sorted member
        have same : ordinaryPhysicalLabel length (sieveSample coordinates sample) p / floor =
            labels sample p := scaled
        exact ((div_eq_iff floorPositive.ne').mp same).trans (mul_comm _ _)
      _ = _ := normalizedRosserFixedGap_scale density (labels sample) (capacity / floor) primes floorPositive
  have physical := normalizedRosserMeanGap_all_cells density primes sorted densityBounds (capacity / floor)
  simp only at physical
  rw [sameCoordinates] at physical
  have upper :
      (averagedPrincipalRejection coordinates length capacity primes density).1 / product =
      (normalizedRosserMeanGap (uniformLabelDraws coordinates) density labels (capacity / floor) primes).1 := by
    unfold averagedPrincipalRejection normalizedRosserMeanGap
    rw [← integral_div]
    exact integral_congr_ae (Filter.Eventually.of_forall (fun sample => congrArg Prod.fst (gapAt sample)))
  have lower :
      (averagedPrincipalRejection coordinates length capacity primes density).2 / product =
      (normalizedRosserMeanGap (uniformLabelDraws coordinates) density labels (capacity / floor) primes).2 := by
    unfold averagedPrincipalRejection normalizedRosserMeanGap
    rw [← integral_div]
    exact integral_congr_ae (Filter.Eventually.of_forall (fun sample => congrArg Prod.snd (gapAt sample)))
  have scale (phase : Bool) :
      (continuousFirstRejectionMass phase (capacity / ((3 / 32 : ℝ) * length)) product 1).toReal =
        product⁻¹ * rosserRealMass phase (capacity / floor) product⁻¹ := by
    rw [continuousFirstRejectionMass_toReal_eq_scaled _ _ productPositive,
      div_div, one_div]
    unfold floor
    ring
  rw [upper, lower, scale true, scale false]
  exact physical

#print axioms averagedPrincipalRejection_ordinary_physical_bounds

end

end UnifiedSievePilot
