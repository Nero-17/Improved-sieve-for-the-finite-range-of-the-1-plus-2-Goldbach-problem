import SprintCentralIntegralCover

namespace UnifiedSievePilot.SprintCentralIntegral

open MeasureTheory Set

noncomputable section

def meshMarkBoundary (cutoff : ℝ) (mesh capacity : ℕ) : ℝ :=
  max (3 / 32) (min (21 / 80) (19 / 40 - (3 / 32) * cutoff * gridCoordinate mesh capacity))

theorem meshMarkBoundary_antitone {cutoff : ℝ} (cutoffPositive : 0 < cutoff) (mesh : ℕ) :
    Antitone (meshMarkBoundary cutoff mesh) := by
  intro lower upper ordered
  unfold meshMarkBoundary
  apply max_le_max_left
  apply min_le_min_left
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left (gridCoordinate_monotone mesh ordered)
    (by positivity)) _

theorem meshMarkBoundary_lower (cutoff : ℝ) (mesh capacity : ℕ) :
    (3 / 32 : ℝ) ≤ meshMarkBoundary cutoff mesh capacity := le_max_left _ _

theorem meshMarkBoundary_upper (cutoff : ℝ) (mesh capacity : ℕ) :
    meshMarkBoundary cutoff mesh capacity ≤ (21 / 80 : ℝ) :=
  max_le (by norm_num) (min_le_left _ _)

theorem meshMarkBoundary_capacityLower {cutoff : ℝ} (cutoffPositive : 0 < cutoff)
    {mesh capacity : ℕ} (bound : gridCoordinate mesh capacity ≤ markedCapacity cutoff (3 / 32)) :
    gridCoordinate mesh capacity ≤ markedCapacity cutoff (meshMarkBoundary cutoff mesh capacity) := by
  have divisor : 0 < (3 / 32 : ℝ) * cutoff := by positivity
  have rawAbove : (3 / 32 : ℝ) ≤ 19 / 40 - (3 / 32) * cutoff * gridCoordinate mesh capacity := by
    unfold markedCapacity at bound
    have scaled := (le_div_iff₀ divisor).mp bound
    nlinarith only [scaled]
  have boundaryBelow : meshMarkBoundary cutoff mesh capacity ≤
      19 / 40 - (3 / 32) * cutoff * gridCoordinate mesh capacity :=
    max_le rawAbove (min_le_right _ _)
  unfold markedCapacity
  apply (le_div_iff₀ divisor).mpr
  nlinarith only [boundaryBelow]

theorem meshMarkBoundary_capacityUpper {cutoff : ℝ} (cutoffPositive : 0 < cutoff)
    {mesh capacity : ℕ} (bound : markedCapacity cutoff (21 / 80) ≤ gridCoordinate mesh capacity) :
    markedCapacity cutoff (meshMarkBoundary cutoff mesh capacity) ≤ gridCoordinate mesh capacity := by
  have divisor : 0 < (3 / 32 : ℝ) * cutoff := by positivity
  have rawBelow : (19 / 40 : ℝ) - (3 / 32) * cutoff * gridCoordinate mesh capacity ≤ 21 / 80 := by
    unfold markedCapacity at bound
    have scaled := (div_le_iff₀ divisor).mp bound
    nlinarith only [scaled]
  have boundaryAbove : 19 / 40 - (3 / 32) * cutoff * gridCoordinate mesh capacity ≤
      meshMarkBoundary cutoff mesh capacity := by
    unfold meshMarkBoundary
    rw [min_eq_right rawBelow]
    exact le_max_right _ _
  unfold markedCapacity
  apply (div_le_iff₀ divisor).mpr
  nlinarith only [boundaryAbove]

theorem meshMarkBoundary_eq_lower {cutoff : ℝ} (cutoffPositive : 0 < cutoff)
    {mesh capacity : ℕ} (bound : markedCapacity cutoff (3 / 32) ≤ gridCoordinate mesh capacity) :
    meshMarkBoundary cutoff mesh capacity = 3 / 32 := by
  have divisor : 0 < (3 / 32 : ℝ) * cutoff := by positivity
  unfold markedCapacity at bound
  have scaled := (div_le_iff₀ divisor).mp bound
  apply le_antisymm _ (meshMarkBoundary_lower _ _ _)
  unfold meshMarkBoundary
  apply max_le le_rfl
  exact (min_le_right _ _).trans (by nlinarith only [scaled])

theorem meshMarkBoundary_eq_upper {cutoff : ℝ} (cutoffPositive : 0 < cutoff)
    {mesh capacity : ℕ} (bound : gridCoordinate mesh capacity ≤ markedCapacity cutoff (21 / 80)) :
    meshMarkBoundary cutoff mesh capacity = 21 / 80 := by
  have divisor : 0 < (3 / 32 : ℝ) * cutoff := by positivity
  unfold markedCapacity at bound
  have scaled := (le_div_iff₀ divisor).mp bound
  apply le_antisymm (meshMarkBoundary_upper _ _ _) _
  apply le_max_of_le_right
  exact le_min le_rfl (by nlinarith only [scaled])

def meshMarkCubicHalfPrice (cutoff : ℝ) (mesh capacity : ℕ) : ℝ :=
  let left := meshMarkBoundary cutoff mesh (capacity + 1)
  let right := meshMarkBoundary cutoff mesh capacity
  let ratio := (right - left) / left
  (ratio - ratio ^ 2 / 2 + ratio ^ 3 / 3) / 2

/-- All state table and capacity comparisons for one exterior interval are consumed here. -/
theorem NaturalExtraGrid.markIntegral_le {mesh topLimit capacityLimit unit : ℕ}
    {untestedBound testedBound extraBound : ℕ → ℕ → ℕ}
    (meshPositive : 0 < mesh) (unitPositive : 0 < unit)
    (base : NaturalUpperGrid mesh topLimit capacityLimit unit untestedBound testedBound)
    (certificate : NaturalExtraGrid mesh topLimit capacityLimit untestedBound extraBound)
    (mass : FirstRejectionMass) (height : ℕ) (aboveMesh : mesh ≤ height)
    (belowLimit : height ≤ topLimit) (capacity : ℕ) (capacityInside : capacity ≤ capacityLimit)
    {cutoff : ℝ} (cutoffPositive : 0 < cutoff)
    (topAtLeastOne : 1 ≤ 1 / cutoff) (topUpper : 1 / cutoff ≤ gridCoordinate mesh height)
    (capacityLower : gridCoordinate mesh capacity ≤ markedCapacity cutoff (3 / 32))
    (capacityUpper : markedCapacity cutoff (21 / 80) ≤ gridCoordinate mesh (capacity + 1))
    (integrable : IntervalIntegrable
      (fun mark => extraMass mass (markedCapacity cutoff mark) (1 / cutoff) / mark)
      volume (meshMarkBoundary cutoff mesh (capacity + 1)) (meshMarkBoundary cutoff mesh capacity)) :
    (1 / 2 : ℝ) * (∫ mark in meshMarkBoundary cutoff mesh (capacity + 1)..meshMarkBoundary cutoff mesh capacity,
      extraMass mass (markedCapacity cutoff mark) (1 / cutoff) / mark) ≤
        ((extraBound height capacity : ℝ) / unit) * meshMarkCubicHalfPrice cutoff mesh capacity := by
  have massBound := certificate.markCell_le meshPositive unitPositive base mass height aboveMesh belowLimit
    capacity capacityInside cutoffPositive topAtLeastOne topUpper
    (meshMarkBoundary_capacityLower cutoffPositive capacityLower)
    (meshMarkBoundary_capacityUpper cutoffPositive capacityUpper)
  have cell := exteriorExtraCell_le
    ((by norm_num : (0 : ℝ) < 3 / 32).trans_le (meshMarkBoundary_lower cutoff mesh (capacity + 1)))
    (meshMarkBoundary_antitone cutoffPositive mesh (by omega : capacity ≤ capacity + 1))
    (by positivity : (0 : ℝ) ≤ (extraBound height capacity : ℝ) / unit)
    (fun mark => extraMass mass (markedCapacity cutoff mark) (1 / cutoff)) integrable massBound
  apply cell.trans_eq
  unfold meshMarkCubicHalfPrice
  ring

/-- Sum exact directed cell bounds over consecutive descending capacities. -/
theorem exterior_consecutive_sum_le (f : ℝ → ℝ) (boundary : ℕ → ℝ) (cost : ℕ → ℝ)
    (first length : ℕ)
    (integrable : ∀ index < length,
      IntervalIntegrable f volume (boundary (first + index + 1)) (boundary (first + index)))
    (upper : ∀ index < length, (1 / 2 : ℝ) *
      (∫ x in boundary (first + index + 1)..boundary (first + index), f x) ≤ cost (first + index)) :
    IntervalIntegrable f volume (boundary (first + length)) (boundary first) ∧
      (1 / 2 : ℝ) * (∫ x in boundary (first + length)..boundary first, f x) ≤
        ∑ index ∈ Finset.range length, cost (first + index) := by
  induction length with
  | zero => simp
  | succ length previous =>
    have old := previous (fun index member => integrable index (by omega))
      (fun index member => upper index (by omega))
    have last := integrable length (by omega)
    have upperLast := upper length (by omega)
    refine ⟨last.trans old.1, ?_⟩
    rw [← Nat.add_assoc first length 1,
      ← intervalIntegral.integral_add_adjacent_intervals last old.1, mul_add, Finset.sum_range_succ]
    exact (add_le_add upperLast old.2).trans_eq (add_comm _ _)

#print axioms NaturalExtraGrid.markIntegral_le
#print axioms exterior_consecutive_sum_le

end

end UnifiedSievePilot.SprintCentralIntegral
