import SprintCentralIntegralMarkGrid
import SprintCentralIntegralCheck
import SprintCentralIntegralExact

namespace UnifiedSievePilot.SprintCentralIntegral

open MeasureTheory Set Finset

private theorem castMin (a b : ℚ) : ((min a b : ℚ) : ℝ) = min (a : ℝ) (b : ℝ) := by
  rcases le_total a b with ordered | ordered
  · rw [min_eq_left ordered, min_eq_left (by exact_mod_cast ordered : (a : ℝ) ≤ (b : ℝ))]
  · rw [min_eq_right ordered, min_eq_right (by exact_mod_cast ordered : (b : ℝ) ≤ (a : ℝ))]

private theorem castMax (a b : ℚ) : ((max a b : ℚ) : ℝ) = max (a : ℝ) (b : ℝ) := by
  rcases le_total a b with ordered | ordered
  · rw [max_eq_right ordered, max_eq_right (by exact_mod_cast ordered : (a : ℝ) ≤ (b : ℝ))]
  · rw [max_eq_left ordered, max_eq_left (by exact_mod_cast ordered : (b : ℝ) ≤ (a : ℝ))]

theorem markEndpointRational_cast (cutoff : ℚ) (mesh capacity : ℕ) :
    (markEndpointRational cutoff mesh capacity : ℝ) = meshMarkBoundary cutoff mesh capacity := by
  unfold markEndpointRational meshMarkBoundary gridCoordinate
  rw [castMax, castMin]
  push_cast
  ring

theorem markCubicRational_cast (cutoff : ℚ) (mesh capacity : ℕ) :
    (markCubicRational cutoff mesh capacity : ℝ) = meshMarkCubicHalfPrice cutoff mesh capacity := by
  unfold markCubicRational meshMarkCubicHalfPrice
  push_cast
  simp only [markEndpointRational_cast]

theorem meshMarkCubicHalfPrice_le_ticks (cutoff : ℚ) (mesh capacity : ℕ) {unit : ℕ}
    (unitPositive : 0 < unit) :
    meshMarkCubicHalfPrice cutoff mesh capacity ≤ (markCubicTicks cutoff mesh capacity unit : ℝ) / unit := by
  rw [← markCubicRational_cast]
  have rounded := ordinaryHighPriceRound_sound (by exact_mod_cast unitPositive : (0 : ℚ) < unit)
    (markCubicRational cutoff mesh capacity)
  have casted :
      (markCubicRational cutoff mesh capacity : ℝ) ≤
        (((ordinaryHighPriceRound unit (markCubicRational cutoff mesh capacity) : ℕ) : ℚ) /
          (unit : ℚ) : ℚ) := by
    exact_mod_cast rounded
  push_cast at casted
  simpa only [markCubicTicks] using casted

theorem endpointCutoff_cast (row : Fin 6) :
    (endpointCutoff row : ℝ) = 25.2 / endpoint row := by
  fin_cases row <;> norm_num [endpointCutoff, endpoint]

set_option maxHeartbeats 1400000 in
theorem continuousPrincipal_endpoints_of_checkedTables (mass : FirstRejectionMass)
    (data : NaturalBounds) (checked : ∀ height, 128 < height → height ≤ 1448 →
      ∀ capacity, capacity ≤ 7335 → gridCellChecked 128 (10 ^ 12) data height capacity = true)
    (row : Fin 6)
    (rootChecked : data.untested (endpointHeight row) (endpointRootCapacity row) ≤ endpointRootBound row)
    (extraChecked : endpointExteriorTicks data row ≤ endpointExteriorBound row) :
    (endpointPrincipalLower row : ℝ) / 10 ^ 6 ≤
      continuousPrincipal mass.untested mass.tested (25.2 / endpoint row) := by
  obtain ⟨base, extraCert⟩ := gridCertificate_of_checked data checked
  have heightLower : 128 ≤ endpointHeight row := by fin_cases row <;> norm_num [endpointHeight]
  have heightUpper : endpointHeight row ≤ 1448 := by fin_cases row <;> norm_num [endpointHeight]
  have rootCapacityInside : endpointRootCapacity row ≤ 7335 := by
    fin_cases row <;> norm_num [endpointRootCapacity]
  have cutoffPositive : (0 : ℝ) < (endpointCutoff row : ℝ) := by
    fin_cases row <;> norm_num [endpointCutoff, endpoint]
  have topLower : (1 : ℝ) ≤ 1 / (endpointCutoff row : ℝ) := by
    fin_cases row <;> norm_num [endpointCutoff, endpoint]
  have topUpper : (1 : ℝ) / (endpointCutoff row : ℝ) ≤ gridCoordinate 128 (endpointHeight row) := by
    fin_cases row <;> norm_num [endpointCutoff, endpoint, gridCoordinate, endpointHeight]
  have rootCapacityLower : gridCoordinate 128 (endpointRootCapacity row) ≤
      (19 / 40 : ℝ) / ((3 / 32) * (endpointCutoff row : ℝ)) := by
    fin_cases row <;> norm_num [endpointCutoff, endpoint, gridCoordinate, endpointRootCapacity]
  have unitPositive : 0 < (10 : ℕ) ^ 12 := by decide
  have meshPositive : 0 < (128 : ℕ) := by decide
  have root := base.root_le meshPositive unitPositive mass (endpointHeight row) heightLower heightUpper
    (endpointRootCapacity row) rootCapacityInside topLower rootCapacityLower topUpper
  have rootBound : mass.untested ((19 / 40 : ℝ) / ((3 / 32) * endpointCutoff row))
      (1 / (endpointCutoff row : ℝ)) ≤ (endpointRootBound row : ℝ) / 10 ^ 12 := by
    have casted : (data.untested (endpointHeight row) (endpointRootCapacity row) : ℝ) ≤
        (endpointRootBound row : ℝ) := by exact_mod_cast rootChecked
    have scaled := div_le_div_of_nonneg_right casted (show (0 : ℝ) ≤ 10 ^ 12 by positivity)
    apply root.trans
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using scaled
  have firstMark : meshMarkBoundary (endpointCutoff row) 128
      (endpointFirstCapacity row + endpointCellCount row) = 3 / 32 := by
    apply meshMarkBoundary_eq_lower cutoffPositive
    fin_cases row <;> norm_num [endpointCutoff, endpoint, gridCoordinate, markedCapacity,
      endpointFirstCapacity, endpointCellCount]
  have lastMark : meshMarkBoundary (endpointCutoff row) 128 (endpointFirstCapacity row) = 21 / 80 := by
    apply meshMarkBoundary_eq_upper cutoffPositive
    fin_cases row <;> norm_num [endpointCutoff, endpoint, gridCoordinate, markedCapacity, endpointFirstCapacity]
  have integrable (index : ℕ) (_ : index < endpointCellCount row) :
      IntervalIntegrable
        (fun mark => extraMass mass (markedCapacity (endpointCutoff row) mark) (1 / (endpointCutoff row : ℝ)) / mark)
        volume (meshMarkBoundary (endpointCutoff row) 128 (endpointFirstCapacity row + index + 1))
          (meshMarkBoundary (endpointCutoff row) 128 (endpointFirstCapacity row + index)) :=
    marked_extra_integrable mass cutoffPositive topLower
      ((by norm_num : (0 : ℝ) < 3 / 32).trans_le (meshMarkBoundary_lower _ _ _))
      (meshMarkBoundary_antitone cutoffPositive 128 (by omega))
  let roundedPrice (capacity : ℕ) : ℝ :=
    ((data.extra (endpointHeight row) capacity * markCubicTicks (endpointCutoff row) 128 capacity (10 ^ 12) : ℕ) : ℝ) /
      10 ^ 24
  have price index (inside : index < endpointCellCount row) :
      (1 / 2 : ℝ) * (∫ mark in
        meshMarkBoundary (endpointCutoff row) 128 (endpointFirstCapacity row + index + 1)..
          meshMarkBoundary (endpointCutoff row) 128 (endpointFirstCapacity row + index),
        extraMass mass (markedCapacity (endpointCutoff row) mark) (1 / (endpointCutoff row : ℝ)) / mark) ≤
          roundedPrice (endpointFirstCapacity row + index) := by
    have lastInside : endpointFirstCapacity row + index ≤
        endpointFirstCapacity row + endpointCellCount row - 1 := by omega
    have capacityInside : endpointFirstCapacity row + index ≤ 7335 := lastInside.trans (by
      fin_cases row <;> norm_num [endpointFirstCapacity, endpointCellCount])
    have lower : gridCoordinate 128 (endpointFirstCapacity row + index) ≤
        markedCapacity (endpointCutoff row) (3 / 32) :=
      (gridCoordinate_monotone 128 lastInside).trans (by
        fin_cases row <;> norm_num [endpointCutoff, endpoint, gridCoordinate, markedCapacity,
          endpointFirstCapacity, endpointCellCount])
    have upper : markedCapacity (endpointCutoff row) (21 / 80) ≤
        gridCoordinate 128 (endpointFirstCapacity row + index + 1) :=
      (show markedCapacity (endpointCutoff row) (21 / 80) ≤
        gridCoordinate 128 (endpointFirstCapacity row + 1) by
          fin_cases row <;> norm_num [endpointCutoff, endpoint, gridCoordinate, markedCapacity, endpointFirstCapacity]).trans
        (gridCoordinate_monotone 128 (by omega))
    have actual := extraCert.markIntegral_le meshPositive unitPositive base mass (endpointHeight row)
      heightLower heightUpper (endpointFirstCapacity row + index) capacityInside cutoffPositive topLower topUpper
      lower upper (integrable index inside)
    refine actual.trans ?_
    have rawBound := meshMarkCubicHalfPrice_le_ticks (endpointCutoff row) 128
      (endpointFirstCapacity row + index) unitPositive
    apply (mul_le_mul_of_nonneg_left rawBound (by positivity)).trans_eq
    unfold roundedPrice
    push_cast
    ring
  have integralBound := exterior_consecutive_sum_le
    (fun mark => extraMass mass (markedCapacity (endpointCutoff row) mark) (1 / (endpointCutoff row : ℝ)) / mark)
    (meshMarkBoundary (endpointCutoff row) 128) roundedPrice
    (endpointFirstCapacity row) (endpointCellCount row) integrable price
  rw [firstMark, lastMark] at integralBound
  have scaleSum : (∑ index ∈ Finset.range (endpointCellCount row),
      roundedPrice (endpointFirstCapacity row + index)) = (endpointExteriorTicks data row : ℝ) / 10 ^ 24 := by
    unfold roundedPrice endpointExteriorTicks
    push_cast
    rw [Finset.sum_div]
  have extraCasted : (endpointExteriorTicks data row : ℝ) ≤ (endpointExteriorBound row : ℝ) := by
    exact_mod_cast extraChecked
  have extraScaled := div_le_div_of_nonneg_right extraCasted (show (0 : ℝ) ≤ 10 ^ 24 by positivity)
  have extraBound := integralBound.2.trans (scaleSum.le.trans extraScaled)
  rw [endpointCutoff_cast] at rootBound integralBound extraBound
  exact continuousPrincipal_endpoints mass row integralBound.1 rootBound extraBound

#print axioms continuousPrincipal_endpoints_of_checkedTables

end UnifiedSievePilot.SprintCentralIntegral
