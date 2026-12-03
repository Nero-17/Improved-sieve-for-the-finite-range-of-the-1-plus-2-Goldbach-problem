import SprintCentralIntegralEndpoint

namespace UnifiedSievePilot.SprintCentralIntegral

open MeasureTheory Set

noncomputable section

theorem markedCapacity_antitone {cutoff : ℝ} (cutoffPositive : 0 < cutoff) :
    Antitone (markedCapacity cutoff) := by
  intro left right ordered
  unfold markedCapacity
  exact div_le_div_of_nonneg_right (sub_le_sub_left ordered _) (by positivity)

theorem NaturalUpperGrid.root_le {mesh topLimit capacityLimit unit : ℕ}
    {untestedBound testedBound : ℕ → ℕ → ℕ}
    (meshPositive : 0 < mesh) (unitPositive : 0 < unit)
    (certificate : NaturalUpperGrid mesh topLimit capacityLimit unit untestedBound testedBound)
    (mass : FirstRejectionMass) (height : ℕ) (aboveMesh : mesh ≤ height)
    (belowLimit : height ≤ topLimit) (capacity : ℕ) (capacityInside : capacity ≤ capacityLimit)
    {actualCapacity actualTop : ℝ} (topAtLeastOne : 1 ≤ actualTop)
    (capacityLower : gridCoordinate mesh capacity ≤ actualCapacity)
    (topUpper : actualTop ≤ gridCoordinate mesh height) :
    mass.untested actualCapacity actualTop ≤ (untestedBound height capacity : ℝ) / unit := by
  have gridTopLower := topAtLeastOne.trans topUpper
  have bound := ((certificate.realCertificate meshPositive unitPositive).sound meshPositive mass height
    aboveMesh belowLimit capacity capacityInside).1
  exact (mass.untested_top actualCapacity topAtLeastOne gridTopLower topUpper).trans
    ((mass.untested_capacity _ gridTopLower capacityLower).trans bound)

theorem NaturalExtraGrid.markCell_le {mesh topLimit capacityLimit unit : ℕ}
    {untestedBound testedBound extraBound : ℕ → ℕ → ℕ}
    (meshPositive : 0 < mesh) (unitPositive : 0 < unit)
    (base : NaturalUpperGrid mesh topLimit capacityLimit unit untestedBound testedBound)
    (certificate : NaturalExtraGrid mesh topLimit capacityLimit untestedBound extraBound)
    (mass : FirstRejectionMass) (height : ℕ) (aboveMesh : mesh ≤ height)
    (belowLimit : height ≤ topLimit) (capacity : ℕ) (capacityInside : capacity ≤ capacityLimit)
    {cutoff left right : ℝ} (cutoffPositive : 0 < cutoff)
    (topAtLeastOne : 1 ≤ 1 / cutoff) (topUpper : 1 / cutoff ≤ gridCoordinate mesh height)
    (capacityLower : gridCoordinate mesh capacity ≤ markedCapacity cutoff right)
    (capacityUpper : markedCapacity cutoff left ≤ gridCoordinate mesh (capacity + 1)) :
    ∀ mark ∈ Icc left right, extraMass mass (markedCapacity cutoff mark) (1 / cutoff) ≤
      (extraBound height capacity : ℝ) / unit := by
  intro mark member
  have anti := markedCapacity_antitone cutoffPositive
  have bound := certificate.sound meshPositive unitPositive base mass height aboveMesh belowLimit
    capacity capacityInside (capacityLower.trans (anti member.2)) ((anti member.1).trans capacityUpper)
  exact (extraMass_monotoneOn mass (markedCapacity cutoff mark) topAtLeastOne
    (topAtLeastOne.trans topUpper) topUpper).trans bound

#print axioms NaturalExtraGrid.markCell_le

end

end UnifiedSievePilot.SprintCentralIntegral
