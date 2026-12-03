import SprintCentralIntegralGrid
import SprintCentralIntegralKernel

namespace UnifiedSievePilot.SprintCentralIntegral

theorem ratio_le_ceilDivide {numerator denominator : ℕ} (positive : 0 < denominator) :
    (numerator : ℝ) / denominator ≤ (ceilDivide numerator denominator : ℝ) := by
  apply (div_le_iff₀ (by exact_mod_cast positive)).mpr
  exact_mod_cast (show numerator ≤ ceilDivide numerator denominator * denominator by
    have residue := Nat.mod_lt (numerator + denominator - 1) positive
    have decomposition := Nat.mod_add_div (numerator + denominator - 1) denominator
    rw [Nat.mul_comm denominator] at decomposition
    unfold ceilDivide
    omega)

theorem clippedThirdNumerator_le (height capacity : ℕ) :
    clippedThirdNumerator height capacity ≤ 3 * height := by
  exact max_le (Nat.mul_le_mul_left 3 (Nat.sub_le _ _)) (min_le_left _ _)

theorem le_clippedThirdNumerator (height capacity : ℕ) :
    3 * (height - 1) ≤ clippedThirdNumerator height capacity := le_max_left _ _

private theorem grid_height_cast {height : ℕ} (positive : 0 < height) :
    ((height - 1 : ℕ) : ℝ) = (height : ℝ) - 1 := by
  rw [Nat.cast_sub (by omega : 1 ≤ height), Nat.cast_one]

theorem grid_continuationEnd {mesh height capacity : ℕ} (meshPositive : 0 < mesh) :
    continuationEnd (gridCoordinate mesh capacity) (gridCoordinate mesh (height - 1))
      (gridCoordinate mesh height) =
        (clippedThirdNumerator height capacity : ℝ) / (3 * (mesh : ℝ)) := by
  have meshReal : (0 : ℝ) < mesh := by exact_mod_cast meshPositive
  have leftScale : (height - 1 : ℕ) ≤ height := Nat.sub_le _ _
  by_cases below : capacity ≤ 3 * (height - 1)
  · have belowReal : ((capacity : ℝ) / (mesh : ℝ)) / 3 ≤
        ((height - 1 : ℕ) : ℝ) / (mesh : ℝ) := by
      have cast : (capacity : ℝ) ≤ ((3 * (height - 1) : ℕ) : ℝ) := by exact_mod_cast below
      push_cast at cast
      rw [div_div, div_le_div_iff₀ (by positivity) meshReal]
      nlinarith only [mul_le_mul_of_nonneg_right cast meshReal.le]
    change gridCoordinate mesh capacity / 3 ≤ gridCoordinate mesh (height - 1) at belowReal
    rw [continuationEnd_eq_left (gridCoordinate_monotone mesh leftScale) belowReal,
      clippedThirdNumerator, max_eq_left ((min_le_right _ _).trans below)]
    unfold gridCoordinate
    push_cast
    field_simp [meshReal.ne']
  by_cases above : 3 * height ≤ capacity
  · have aboveReal : (height : ℝ) / (mesh : ℝ) ≤ ((capacity : ℝ) / (mesh : ℝ)) / 3 := by
      have cast : ((3 * height : ℕ) : ℝ) ≤ (capacity : ℝ) := by exact_mod_cast above
      push_cast at cast
      rw [div_div, div_le_div_iff₀ meshReal (by positivity)]
      nlinarith only [mul_le_mul_of_nonneg_right cast meshReal.le]
    change gridCoordinate mesh height ≤ gridCoordinate mesh capacity / 3 at aboveReal
    have leftReal := gridCoordinate_monotone mesh leftScale
    rw [continuationEnd, max_eq_right (leftReal.trans aboveReal), min_eq_left aboveReal,
      clippedThirdNumerator, min_eq_left above,
      max_eq_right (Nat.mul_le_mul_left 3 leftScale)]
    unfold gridCoordinate
    push_cast
    field_simp [meshReal.ne']
  have belowReal : ((height - 1 : ℕ) : ℝ) / (mesh : ℝ) ≤
      ((capacity : ℝ) / (mesh : ℝ)) / 3 := by
    have cast : ((3 * (height - 1) : ℕ) : ℝ) ≤ (capacity : ℝ) := by
      exact_mod_cast (show 3 * (height - 1) ≤ capacity by omega)
    push_cast at cast
    rw [div_div, div_le_div_iff₀ meshReal (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right cast meshReal.le]
  have aboveReal : ((capacity : ℝ) / (mesh : ℝ)) / 3 ≤ (height : ℝ) / (mesh : ℝ) := by
    have cast : (capacity : ℝ) ≤ ((3 * height : ℕ) : ℝ) := by
      exact_mod_cast (show capacity ≤ 3 * height by omega)
    push_cast at cast
    rw [div_div, div_le_div_iff₀ (by positivity) meshReal]
    nlinarith only [mul_le_mul_of_nonneg_right cast meshReal.le]
  change gridCoordinate mesh (height - 1) ≤ gridCoordinate mesh capacity / 3 at belowReal
  change gridCoordinate mesh capacity / 3 ≤ gridCoordinate mesh height at aboveReal
  have capacityUpper : capacity ≤ 3 * height := by omega
  have capacityLower : 3 * (height - 1) ≤ capacity := by omega
  rw [continuationEnd, max_eq_right belowReal, min_eq_right aboveReal, clippedThirdNumerator,
    min_eq_right capacityUpper, max_eq_right capacityLower]
  unfold gridCoordinate
  rw [div_div, mul_comm (mesh : ℝ)]

private theorem grid_relativeWidth {mesh height : ℕ} (meshPositive : 0 < mesh)
    (aboveOne : 1 < height) :
    (gridCoordinate mesh height - gridCoordinate mesh (height - 1)) /
      gridCoordinate mesh (height - 1) = 1 / ((height - 1 : ℕ) : ℝ) := by
  have meshReal : (0 : ℝ) < mesh := by exact_mod_cast meshPositive
  have leftReal : (0 : ℝ) < (height - 1 : ℕ) := by
    exact_mod_cast (show 0 < height - 1 by omega)
  unfold gridCoordinate
  rw [← sub_div]
  have unitWidth : (height : ℝ) - ((height - 1 : ℕ) : ℝ) = 1 := by
    rw [grid_height_cast (by omega)]
    ring
  rw [unitWidth]
  field_simp [meshReal.ne', leftReal.ne']

private theorem grid_rejectSize {mesh height : ℕ} (meshPositive : 0 < mesh)
    (aboveOne : 1 < height) :
    1 / gridCoordinate mesh (height - 1) - 1 / gridCoordinate mesh height =
      (mesh : ℝ) / ((height - 1 : ℕ) * height : ℕ) := by
  have meshReal : (0 : ℝ) < mesh := by exact_mod_cast meshPositive
  have leftReal : (0 : ℝ) < (height - 1 : ℕ) := by
    exact_mod_cast (show 0 < height - 1 by omega)
  have rightReal : (0 : ℝ) < height := by exact_mod_cast (show 0 < height by omega)
  unfold gridCoordinate
  push_cast
  field_simp [meshReal.ne', leftReal.ne', rightReal.ne']
  rw [grid_height_cast (by omega)]
  ring

theorem grid_testedWidth {mesh height capacity : ℕ} (meshPositive : 0 < mesh)
    (aboveOne : 1 < height) :
    (continuationEnd (gridCoordinate mesh capacity) (gridCoordinate mesh (height - 1))
      (gridCoordinate mesh height) - gridCoordinate mesh (height - 1)) /
        gridCoordinate mesh (height - 1) =
          ((clippedThirdNumerator height capacity - 3 * (height - 1) : ℕ) : ℝ) /
            ((3 * (height - 1) : ℕ) : ℝ) := by
  rw [grid_continuationEnd meshPositive, Nat.cast_sub (le_clippedThirdNumerator height capacity)]
  unfold gridCoordinate
  have meshReal : (0 : ℝ) < mesh := by exact_mod_cast meshPositive
  have leftReal : (0 : ℝ) < (height - 1 : ℕ) := by
    exact_mod_cast (show 0 < height - 1 by omega)
  push_cast
  field_simp [meshReal.ne', leftReal.ne']
  <;> ring

private theorem grid_testedSingleton {mesh height capacity : ℕ} (meshPositive : 0 < mesh)
    (aboveOne : 1 < height) :
    1 / continuationEnd (gridCoordinate mesh capacity) (gridCoordinate mesh (height - 1))
      (gridCoordinate mesh height) - 1 / gridCoordinate mesh height =
        (((3 * height - clippedThirdNumerator height capacity) * mesh : ℕ) : ℝ) /
          ((clippedThirdNumerator height capacity * height : ℕ) : ℝ) := by
  rw [grid_continuationEnd meshPositive]
  unfold gridCoordinate
  have meshReal : (0 : ℝ) < mesh := by exact_mod_cast meshPositive
  have rightReal : (0 : ℝ) < height := by exact_mod_cast (show 0 < height by omega)
  have clipReal : (0 : ℝ) < clippedThirdNumerator height capacity := by
    exact_mod_cast ((show 0 < 3 * (height - 1) by omega).trans_le
      (le_clippedThirdNumerator height capacity))
  rw [Nat.cast_mul, Nat.cast_sub (clippedThirdNumerator_le height capacity)]
  push_cast
  field_simp [meshReal.ne', clipReal.ne', rightReal.ne']
  <;> ring

/-- The arithmetic proof interface for the exact outward-rounded upper table. -/
structure NaturalUpperGrid (mesh topLimit capacityLimit unit : ℕ)
    (untestedBound testedBound : ℕ → ℕ → ℕ) : Prop where
  untested_step : ∀ height, mesh < height → height ≤ topLimit → ∀ capacity, capacity ≤ capacityLimit →
    untestedBound (height - 1) capacity + ceilDivide (testedBound height (capacity - height)) (height - 1) ≤
      untestedBound height capacity
  tested_reject : ∀ height, mesh < height → height ≤ topLimit →
    ∀ capacity, capacity ≤ capacityLimit → capacity < height →
    testedBound (height - 1) capacity + ceilDivide (mesh * unit) ((height - 1) * height) ≤
      testedBound height capacity
  tested_step : ∀ height, mesh < height → height ≤ topLimit →
    ∀ capacity, capacity ≤ capacityLimit → height ≤ capacity →
    let stop := clippedThirdNumerator height capacity
    testedBound (height - 1) capacity +
      ceilDivide ((stop - 3 * (height - 1)) * untestedBound height (capacity - height)) (3 * (height - 1)) +
      ceilDivide ((3 * height - stop) * mesh * unit) (stop * height) ≤ testedBound height capacity

set_option maxHeartbeats 1100000 in
theorem NaturalUpperGrid.realCertificate {mesh topLimit capacityLimit unit : ℕ}
    {untestedBound testedBound : ℕ → ℕ → ℕ}
    (meshPositive : 0 < mesh) (unitPositive : 0 < unit)
    (certificate : NaturalUpperGrid mesh topLimit capacityLimit unit untestedBound testedBound) :
    UpperGridCertificate mesh topLimit capacityLimit
      (fun height capacity => (untestedBound height capacity : ℝ) / unit)
      (fun height capacity => (testedBound height capacity : ℝ) / unit) := by
  have unitReal : (0 : ℝ) < unit := by exact_mod_cast unitPositive
  constructor
  · intro capacity _
    positivity
  · intro capacity _
    positivity
  · intro height aboveMesh heightInside capacity capacityInside
    have aboveOne : 1 < height := by omega
    have denom : 0 < height - 1 := by omega
    have denomReal : (0 : ℝ) < (height - 1 : ℕ) := by exact_mod_cast denom
    have checked : (untestedBound (height - 1) capacity : ℝ) +
          (ceilDivide (testedBound height (capacity - height)) (height - 1) : ℝ) ≤
            (untestedBound height capacity : ℝ) := by
      exact_mod_cast certificate.untested_step height aboveMesh heightInside capacity capacityInside
    have bound := ratio_le_ceilDivide (numerator := testedBound height (capacity - height)) denom
    dsimp only
    rw [show (gridCoordinate mesh height - gridCoordinate mesh (height - 1)) *
        ((testedBound height (capacity - height) : ℝ) / unit) /
        gridCoordinate mesh (height - 1) =
          ((gridCoordinate mesh height - gridCoordinate mesh (height - 1)) /
            gridCoordinate mesh (height - 1)) * ((testedBound height (capacity - height) : ℝ) / unit) by ring,
      grid_relativeWidth meshPositive aboveOne]
    have rearranged : (1 / ((height - 1 : ℕ) : ℝ)) *
        ((testedBound height (capacity - height) : ℝ) / unit) =
          ((testedBound height (capacity - height) : ℝ) / ((height - 1 : ℕ) : ℝ)) / unit := by ring
    rw [rearranged, ← add_div]
    exact div_le_div_of_nonneg_right ((add_le_add le_rfl bound).trans checked) unitReal.le
  · intro height aboveMesh heightInside capacity capacityInside reject
    have aboveOne : 1 < height := by omega
    have denom : 0 < (height - 1) * height := Nat.mul_pos (by omega) (by omega)
    have checked : (testedBound (height - 1) capacity : ℝ) +
          (ceilDivide (mesh * unit) ((height - 1) * height) : ℝ) ≤
            (testedBound height capacity : ℝ) := by
      exact_mod_cast certificate.tested_reject height aboveMesh heightInside capacity capacityInside reject
    have bound := ratio_le_ceilDivide (numerator := mesh * unit) denom
    rw [grid_rejectSize meshPositive aboveOne]
    have rearranged : (mesh : ℝ) / ((height - 1) * height : ℕ) =
        (((mesh * unit : ℕ) : ℝ) / ((height - 1) * height : ℕ)) / unit := by
      push_cast
      field_simp [unitReal.ne']
    rw [rearranged, ← add_div]
    exact div_le_div_of_nonneg_right ((add_le_add le_rfl bound).trans checked) unitReal.le
  · intro height aboveMesh heightInside capacity capacityInside accepted
    have aboveOne : 1 < height := by omega
    let stop := clippedThirdNumerator height capacity
    have stopPositive : 0 < stop := (show 0 < 3 * (height - 1) by omega).trans_le
      (le_clippedThirdNumerator height capacity)
    have denomWidth : 0 < 3 * (height - 1) := by omega
    have denomSingleton : 0 < stop * height := Nat.mul_pos stopPositive (by omega)
    have checked : (testedBound (height - 1) capacity : ℝ) +
          (ceilDivide ((stop - 3 * (height - 1)) * untestedBound height (capacity - height))
            (3 * (height - 1)) : ℝ) + (ceilDivide ((3 * height - stop) * mesh * unit) (stop * height) : ℝ) ≤
              (testedBound height capacity : ℝ) := by
      have exactBound := certificate.tested_step height aboveMesh heightInside capacity capacityInside accepted
      dsimp only at exactBound
      exact_mod_cast exactBound
    have widthBound := ratio_le_ceilDivide
      (numerator := (stop - 3 * (height - 1)) * untestedBound height (capacity - height)) denomWidth
    have singletonBound := ratio_le_ceilDivide (numerator := (3 * height - stop) * mesh * unit) denomSingleton
    dsimp only
    rw [show (continuationEnd (gridCoordinate mesh capacity) (gridCoordinate mesh (height - 1))
          (gridCoordinate mesh height) - gridCoordinate mesh (height - 1)) *
          ((untestedBound height (capacity - height) : ℝ) / unit) / gridCoordinate mesh (height - 1) =
            ((continuationEnd (gridCoordinate mesh capacity) (gridCoordinate mesh (height - 1))
                (gridCoordinate mesh height) - gridCoordinate mesh (height - 1)) /
              gridCoordinate mesh (height - 1)) * ((untestedBound height (capacity - height) : ℝ) / unit) by ring,
      grid_testedWidth meshPositive aboveOne, grid_testedSingleton meshPositive aboveOne]
    change _ + (((stop - 3 * (height - 1) : ℕ) : ℝ) / ((3 * (height - 1) : ℕ) : ℝ)) *
        ((untestedBound height (capacity - height) : ℝ) / unit) +
      ((((3 * height - stop) * mesh : ℕ) : ℝ) / ((stop * height : ℕ) : ℝ)) ≤ _
    rw [show (((stop - 3 * (height - 1) : ℕ) : ℝ) / ((3 * (height - 1) : ℕ) : ℝ)) *
        ((untestedBound height (capacity - height) : ℝ) / unit) =
          ((((stop - 3 * (height - 1)) * untestedBound height (capacity - height) : ℕ) : ℝ) /
            ((3 * (height - 1) : ℕ) : ℝ)) / unit by
          push_cast
          ring,
      show ((((3 * height - stop) * mesh : ℕ) : ℝ) / ((stop * height : ℕ) : ℝ)) =
          ((((3 * height - stop) * mesh * unit : ℕ) : ℝ) / ((stop * height : ℕ) : ℝ)) / unit by
          push_cast
          field_simp [unitReal.ne'],
      ← add_div, ← add_div]
    exact div_le_div_of_nonneg_right ((add_le_add (add_le_add le_rfl widthBound) singletonBound).trans checked)
      unitReal.le

#print axioms NaturalUpperGrid.realCertificate

end UnifiedSievePilot.SprintCentralIntegral
