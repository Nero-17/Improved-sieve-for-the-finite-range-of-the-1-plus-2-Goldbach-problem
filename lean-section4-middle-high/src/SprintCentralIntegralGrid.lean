import SprintCentralIntegralRecurrence

namespace UnifiedSievePilot.SprintCentralIntegral

open MeasureTheory Set

noncomputable section

/-- Both top label and residual capacity use the same mesh. -/
def gridCoordinate (mesh index : ℕ) : ℝ := (index : ℝ) / (mesh : ℝ)

theorem gridCoordinate_monotone (mesh : ℕ) : Monotone (gridCoordinate mesh) := by
  intro smaller larger ordered
  exact div_le_div_of_nonneg_right (by exact_mod_cast ordered) (by positivity)

theorem gridCoordinate_self {mesh : ℕ} (meshPositive : 0 < mesh) :
    gridCoordinate mesh mesh = 1 :=
  div_self (by exact_mod_cast meshPositive.ne')

theorem gridCoordinate_sub (mesh capacity height : ℕ) :
    gridCoordinate mesh (capacity - height) =
      max 0 (gridCoordinate mesh capacity - gridCoordinate mesh height) := by
  unfold gridCoordinate
  by_cases ordered : height ≤ capacity
  · rw [Nat.cast_sub ordered, sub_div, max_eq_right]
    exact sub_nonneg.mpr (div_le_div_of_nonneg_right (by exact_mod_cast ordered) (by positivity))
  · rw [Nat.sub_eq_zero_of_le (show capacity ≤ height by omega), Nat.cast_zero, zero_div, max_eq_left]
    exact sub_nonpos.mpr (div_le_div_of_nonneg_right
      (by exact_mod_cast (show capacity ≤ height by omega)) (by positivity))

theorem continuationEnd_eq_left {capacity left right : ℝ} (ordered : left ≤ right)
    (rejects : capacity / 3 ≤ left) : continuationEnd capacity left right = left := by
  rw [continuationEnd, max_eq_left rejects, min_eq_right ordered]

/-- A certificate is checked on a finite rectangle. The table entries are real
casts of outward-rounded naturals divided by the certificate's common scale. -/
structure UpperGridCertificate (mesh topLimit capacityLimit : ℕ)
    (untestedBound testedBound : ℕ → ℕ → ℝ) : Prop where
  untested_initial : ∀ capacity ≤ capacityLimit, 0 ≤ untestedBound mesh capacity
  tested_initial : ∀ capacity ≤ capacityLimit, 0 ≤ testedBound mesh capacity
  untested_step : ∀ height, mesh < height → height ≤ topLimit → ∀ capacity, capacity ≤ capacityLimit →
    let left := gridCoordinate mesh (height - 1)
    let right := gridCoordinate mesh height
    untestedBound (height - 1) capacity + (right - left) * testedBound height (capacity - height) / left ≤
      untestedBound height capacity
  tested_reject : ∀ height, mesh < height → height ≤ topLimit →
    ∀ capacity, capacity ≤ capacityLimit → capacity < height →
    testedBound (height - 1) capacity + (1 / gridCoordinate mesh (height - 1) -
      1 / gridCoordinate mesh height) ≤ testedBound height capacity
  tested_step : ∀ height, mesh < height → height ≤ topLimit →
    ∀ capacity, capacity ≤ capacityLimit → height ≤ capacity →
    let left := gridCoordinate mesh (height - 1)
    let right := gridCoordinate mesh height
    let stop := continuationEnd (gridCoordinate mesh capacity) left right
    testedBound (height - 1) capacity +
      (stop - left) * untestedBound height (capacity - height) / left +
      (1 / stop - 1 / right) ≤ testedBound height capacity

set_option maxHeartbeats 700000 in
theorem UpperGridCertificate.sound {mesh topLimit capacityLimit : ℕ}
    {untestedBound testedBound : ℕ → ℕ → ℝ} (meshPositive : 0 < mesh)
    (certificate : UpperGridCertificate mesh topLimit capacityLimit untestedBound testedBound)
    (mass : FirstRejectionMass) (height : ℕ) (aboveMesh : mesh ≤ height)
    (belowLimit : height ≤ topLimit) (capacity : ℕ) (capacityInside : capacity ≤ capacityLimit) :
    mass.untested (gridCoordinate mesh capacity) (gridCoordinate mesh height) ≤
      untestedBound height capacity ∧
    mass.tested (gridCoordinate mesh capacity) (gridCoordinate mesh height) ≤
      testedBound height capacity := by
  induction height using Nat.strong_induction_on generalizing capacity with
  | ind height previousHeight =>
    rcases aboveMesh.eq_or_lt with equal | aboveMesh
    · subst height
      rw [gridCoordinate_self meshPositive, mass.untested_one, mass.tested_one]
      exact ⟨certificate.untested_initial capacity capacityInside,
        certificate.tested_initial capacity capacityInside⟩
    have previousAbove : mesh ≤ height - 1 := by omega
    have previousSmaller : height - 1 < height := by omega
    have heightPositive : 0 < height := by omega
    have one_le_left : 1 ≤ gridCoordinate mesh (height - 1) := by
      rw [← gridCoordinate_self meshPositive]
      exact gridCoordinate_monotone mesh previousAbove
    have left_le_right : gridCoordinate mesh (height - 1) ≤ gridCoordinate mesh height :=
      gridCoordinate_monotone mesh (by omega)
    have leftPositive := zero_lt_one.trans_le one_le_left
    induction capacity using Nat.strong_induction_on with
    | ind capacity previousCapacity =>
      have previous := previousHeight (height - 1) previousSmaller previousAbove
        (by omega) capacity capacityInside
      have testedCurrent :
          mass.tested (gridCoordinate mesh capacity) (gridCoordinate mesh height) ≤
            testedBound height capacity := by
        by_cases reject : capacity < height
        · have belowLeft : gridCoordinate mesh capacity ≤ gridCoordinate mesh (height - 1) :=
            gridCoordinate_monotone mesh (by omega)
          have endLeft : continuationEnd (gridCoordinate mesh capacity)
              (gridCoordinate mesh (height - 1)) (gridCoordinate mesh height) =
                gridCoordinate mesh (height - 1) :=
            continuationEnd_eq_left left_le_right (by linarith)
          rw [mass.tested_step _ _ _ one_le_left left_le_right, endLeft,
            intervalIntegral.integral_same, add_zero,
            integral_reciprocalSquare leftPositive left_le_right]
          exact (add_le_add previous.2 le_rfl).trans
            (certificate.tested_reject height aboveMesh belowLimit capacity capacityInside reject)
        · have reducedSmaller : capacity - height < capacity := by omega
          have reduced := previousCapacity (capacity - height) reducedSmaller (by omega)
          have checked := certificate.tested_step height aboveMesh belowLimit capacity capacityInside (by omega)
          have raised := mass.tested_step_le (gridCoordinate mesh capacity)
            (untestedBound := untestedBound height (capacity - height)) one_le_left left_le_right
            (by rw [← gridCoordinate_sub]; exact reduced.1)
          dsimp only at checked
          exact raised.trans ((add_le_add (add_le_add previous.2 le_rfl) le_rfl).trans checked)
      have reducedTested :
          mass.tested (gridCoordinate mesh (capacity - height)) (gridCoordinate mesh height) ≤
            testedBound height (capacity - height) := by
        by_cases capacityZero : capacity = 0
        · simpa [capacityZero] using testedCurrent
        · exact (previousCapacity (capacity - height) (by omega) (by omega)).2
      have checked := certificate.untested_step height aboveMesh belowLimit capacity capacityInside
      dsimp only at checked
      have raised := mass.untested_step_le (gridCoordinate mesh capacity)
        (testedBound := testedBound height (capacity - height)) one_le_left left_le_right
        (by rw [← gridCoordinate_sub]; exact reducedTested)
      exact ⟨raised.trans ((add_le_add previous.1 le_rfl).trans checked), testedCurrent⟩

#print axioms UpperGridCertificate.sound

end

end UnifiedSievePilot.SprintCentralIntegral
