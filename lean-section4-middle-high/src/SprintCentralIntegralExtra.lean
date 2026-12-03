import SprintCentralIntegralInteger

namespace UnifiedSievePilot.SprintCentralIntegral

open MeasureTheory Set

noncomputable section

/-- The singleton part with the lowest label normalized to one. -/
def singletonMass (capacity top : ℝ) : ℝ :=
  1 / continuationEnd capacity 1 top - 1 / top

def extraMass (mass : FirstRejectionMass) (capacity top : ℝ) : ℝ :=
  mass.tested capacity top - singletonMass capacity top

theorem singletonMass_one (capacity : ℝ) : singletonMass capacity 1 = 0 := by
  simp [singletonMass, continuationEnd, min_eq_left (le_max_left (1 : ℝ) (capacity / 3))]

theorem extraMass_one (mass : FirstRejectionMass) (capacity : ℝ) : extraMass mass capacity 1 = 0 := by
  simp [extraMass, singletonMass_one, mass.tested_one]

/-- The exact singleton mass splits at any intermediate top label. -/
theorem singletonMass_step (capacity : ℝ) {left right : ℝ}
    (leftLower : 1 ≤ left) (ordered : left ≤ right) :
    singletonMass capacity right = singletonMass capacity left +
      (1 / continuationEnd capacity left right - 1 / right) := by
  unfold singletonMass
  by_cases rejects : capacity / 3 ≤ left
  · have earlier : max 1 (capacity / 3) ≤ left := max_le leftLower rejects
    rw [continuationEnd_eq_left ordered rejects]
    simp only [continuationEnd, min_eq_right earlier, min_eq_right (earlier.trans ordered)]
    ring
  · have accepts : left ≤ capacity / 3 := le_of_not_ge rejects
    simp only [continuationEnd, max_eq_right (leftLower.trans accepts),
      max_eq_right accepts, min_eq_left accepts]
    ring

theorem extraMass_step (mass : FirstRejectionMass) (capacity : ℝ) {left right : ℝ}
    (leftLower : 1 ≤ left) (ordered : left ≤ right) :
    extraMass mass capacity right = extraMass mass capacity left +
      ∫ label in left..continuationEnd capacity left right,
        mass.untested (capacity - label) label / label := by
  rw [extraMass, mass.tested_step capacity left right leftLower ordered,
    integral_reciprocalSquare
      (zero_lt_one.trans_le (leftLower.trans (left_le_continuationEnd ordered)))
      (continuationEnd_le_right (capacity := capacity) (left := left) (right := right)),
    singletonMass_step capacity leftLower ordered, extraMass]
  ring

theorem extraMass_monotoneOn (mass : FirstRejectionMass) (capacity : ℝ) :
    MonotoneOn (extraMass mass capacity) (Ici 1) := by
  intro left leftLower right _ ordered
  rw [extraMass_step mass capacity leftLower ordered]
  apply le_add_of_nonneg_right
  apply intervalIntegral.integral_nonneg (left_le_continuationEnd ordered)
  intro label member
  have labelLower : 1 ≤ label := leftLower.trans member.1
  exact div_nonneg (mass.untested_nonneg _ labelLower) (zero_le_one.trans labelLower)

/-- Integer certificate for every continuation-only upper entry. -/
structure NaturalExtraGrid (mesh topLimit capacityLimit : ℕ)
    (untestedBound extraBound : ℕ → ℕ → ℕ) : Prop where
  step : ∀ height, mesh < height → height ≤ topLimit → ∀ capacity, capacity ≤ capacityLimit →
    let stop := clippedThirdNumerator height (capacity + 1)
    extraBound (height - 1) capacity +
      ceilDivide ((stop - 3 * (height - 1)) * untestedBound height (capacity - height)) (3 * (height - 1)) ≤
      extraBound height capacity

set_option maxHeartbeats 800000 in
theorem NaturalExtraGrid.sound {mesh topLimit capacityLimit unit : ℕ}
    {untestedBound testedBound extraBound : ℕ → ℕ → ℕ}
    (meshPositive : 0 < mesh) (unitPositive : 0 < unit)
    (base : NaturalUpperGrid mesh topLimit capacityLimit unit untestedBound testedBound)
    (certificate : NaturalExtraGrid mesh topLimit capacityLimit untestedBound extraBound)
    (mass : FirstRejectionMass) (height : ℕ) (aboveMesh : mesh ≤ height)
    (belowLimit : height ≤ topLimit) (capacity : ℕ) (capacityInside : capacity ≤ capacityLimit)
    {actualCapacity : ℝ} (capacityLower : gridCoordinate mesh capacity ≤ actualCapacity)
    (capacityUpper : actualCapacity ≤ gridCoordinate mesh (capacity + 1)) :
    extraMass mass actualCapacity (gridCoordinate mesh height) ≤ (extraBound height capacity : ℝ) / unit := by
  have unitReal : (0 : ℝ) < unit := by exact_mod_cast unitPositive
  induction height using Nat.strong_induction_on with
  | ind height previousHeight =>
    rcases aboveMesh.eq_or_lt with equal | aboveMesh
    · subst height
      rw [gridCoordinate_self meshPositive, extraMass_one]
      positivity
    have previousAbove : mesh ≤ height - 1 := by omega
    have previousSmaller : height - 1 < height := by omega
    have aboveOne : 1 < height := by omega
    have one_le_left : 1 ≤ gridCoordinate mesh (height - 1) := by
      rw [← gridCoordinate_self meshPositive]
      exact gridCoordinate_monotone mesh previousAbove
    have left_le_right : gridCoordinate mesh (height - 1) ≤ gridCoordinate mesh height :=
      gridCoordinate_monotone mesh (by omega)
    have previousBound := previousHeight (height - 1) previousSmaller previousAbove (by omega)
    have baseBound := ((base.realCertificate meshPositive unitPositive).sound meshPositive mass height
      aboveMesh.le belowLimit (capacity - height) (by omega)).1
    have integralBound := mass.tested_extraIntegral_le
      (untestedBound := (untestedBound height (capacity - height) : ℝ) / unit)
      capacityLower capacityUpper one_le_left left_le_right
      (by rw [← gridCoordinate_sub]; exact baseBound)
    rw [extraMass_step mass actualCapacity one_le_left left_le_right]
    apply (add_le_add previousBound integralBound).trans
    let stop := clippedThirdNumerator height (capacity + 1)
    have denomWidth : 0 < 3 * (height - 1) := by omega
    have checked : (extraBound (height - 1) capacity : ℝ) +
          (ceilDivide ((stop - 3 * (height - 1)) * untestedBound height (capacity - height))
            (3 * (height - 1)) : ℝ) ≤ (extraBound height capacity : ℝ) := by
      have exactBound := certificate.step height aboveMesh belowLimit capacity capacityInside
      dsimp only at exactBound
      exact_mod_cast exactBound
    have widthBound := ratio_le_ceilDivide
      (numerator := (stop - 3 * (height - 1)) * untestedBound height (capacity - height)) denomWidth
    rw [show (continuationEnd (gridCoordinate mesh (capacity + 1)) (gridCoordinate mesh (height - 1))
          (gridCoordinate mesh height) - gridCoordinate mesh (height - 1)) *
          ((untestedBound height (capacity - height) : ℝ) / unit) / gridCoordinate mesh (height - 1) =
            ((continuationEnd (gridCoordinate mesh (capacity + 1)) (gridCoordinate mesh (height - 1))
                (gridCoordinate mesh height) - gridCoordinate mesh (height - 1)) /
              gridCoordinate mesh (height - 1)) * ((untestedBound height (capacity - height) : ℝ) / unit) by ring,
      grid_testedWidth meshPositive aboveOne]
    change _ + (((stop - 3 * (height - 1) : ℕ) : ℝ) / ((3 * (height - 1) : ℕ) : ℝ)) *
        ((untestedBound height (capacity - height) : ℝ) / unit) ≤ _
    rw [show (((stop - 3 * (height - 1) : ℕ) : ℝ) / ((3 * (height - 1) : ℕ) : ℝ)) *
        ((untestedBound height (capacity - height) : ℝ) / unit) =
          ((((stop - 3 * (height - 1)) * untestedBound height (capacity - height) : ℕ) : ℝ) /
            ((3 * (height - 1) : ℕ) : ℝ)) / unit by
          push_cast
          ring, ← add_div]
    exact div_le_div_of_nonneg_right ((add_le_add le_rfl widthBound).trans checked) unitReal.le

#print axioms NaturalExtraGrid.sound

end

end UnifiedSievePilot.SprintCentralIntegral
