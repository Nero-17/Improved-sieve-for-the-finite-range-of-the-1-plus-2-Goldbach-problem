import SprintRosserPhysicalStep
import SprintRosserUniformTransport

namespace UnifiedSievePilot

open MeasureTheory

noncomputable section

/-- The labels scaled by the smallest cell endpoint. The endpoint after all
cells is the reciprocal of the survival product of the actual prime list. -/
def rosserUnitFloorLabels (density : ℕ → ℝ) (primes : List ℕ)
    (coordinates : Finset ℕ) (sample : ↥coordinates → ℝ) (prime : ℕ) : ℝ :=
  rosserCellLabel (sieveProduct density (primes.filter (fun q => decide (q < prime))))⁻¹
    (density prime) (sieveSample coordinates sample prime)

private theorem measurable_rosserUnitFloorLabels (density : ℕ → ℝ) (primes : List ℕ)
    (coordinates : Finset ℕ) (prime : ℕ) :
    Measurable (fun sample : ↥coordinates → ℝ =>
      rosserUnitFloorLabels density primes coordinates sample prime) := by
  have sampleMeasurable : Measurable (fun sample : ↥coordinates → ℝ =>
      sieveSample coordinates sample prime) := by
    by_cases member : prime ∈ coordinates
    · simpa only [sieveSample, member, dite_true] using measurable_pi_apply
        (⟨prime, member⟩ : ↥coordinates)
    · simp [sieveSample, member]
  unfold rosserUnitFloorLabels rosserCellLabel
  fun_prop

private theorem sieveProduct_le_one_of_density {density : ℕ → ℝ} (primes : List ℕ)
    (densityBounds : ∀ p ∈ primes, 0 < density p ∧ density p < 1) :
    sieveProduct density primes ≤ 1 := by
  induction primes with
  | nil => exact le_rfl
  | cons head tail ih =>
    have headBounds := densityBounds head (by simp)
    have tailBound := ih (fun p member => densityBounds p (List.mem_cons_of_mem head member))
    unfold sieveProduct
    nlinarith only [mul_le_mul_of_nonneg_left tailBound (sub_nonneg.mpr headBounds.2.le), headBounds.1]

private theorem rosserUnitFloorLabels_cons_eq (density : ℕ → ℝ) {largest : ℕ} {primes : List ℕ}
    (ordered : ∀ p ∈ primes, largest > p) (disjoint : Disjoint ({largest} : Finset ℕ) primes.toFinset)
    (input : ℝ × (↥primes.toFinset → ℝ)) (prime : ℕ) (member : prime ∈ largest :: primes) :
    rosserUnitFloorLabels density (largest :: primes) (({largest} : Finset ℕ) ∪ primes.toFinset)
      (rosserMergeUniformDraw largest primes.toFinset disjoint input) prime =
      rosserInsertDraw largest
        (rosserCellLabel (sieveProduct density primes)⁻¹ (density largest))
        (rosserUnitFloorLabels density primes primes.toFinset) input prime := by
  rcases List.mem_cons.mp member with rfl | member
  · have filtered : (prime :: primes).filter (fun p => decide (p < prime)) = primes := by
      simp only [List.filter_cons, lt_irrefl, decide_false, Bool.false_eq_true, ite_false]
      exact List.filter_eq_self.mpr (fun p hp => decide_eq_true (ordered p hp))
    simp only [rosserUnitFloorLabels, filtered, rosserInsertDraw, ite_true,
      sieveSample_rosserMergeUniformDraw_at_prime]
  · have less := ordered prime member
    have different := ne_of_lt less
    have notReverse : ¬largest < prime := not_lt_of_ge less.le
    simp only [rosserUnitFloorLabels, rosserInsertDraw, different, ite_false,
      sieveSample_rosserMergeUniformDraw_at_tail largest primes.toFinset disjoint input
        (List.mem_toFinset.mpr member), List.filter_cons, notReverse, decide_false, Bool.false_eq_true, ite_false]

/-- The positive, normalized rejection costs of the full finite independent
physical prime family are bounded by the two concrete continuous masses. -/
theorem normalizedRosserMeanGap_all_cells (density : ℕ → ℝ) (primes : List ℕ)
    (ordered : primes.Pairwise (· > ·))
    (densityBounds : ∀ p ∈ primes, 0 < density p ∧ density p < 1) (capacity : ℝ) :
    let right := (sieveProduct density primes)⁻¹
    let gap := normalizedRosserMeanGap (uniformLabelDraws primes.toFinset) density
      (rosserUnitFloorLabels density primes primes.toFinset) capacity primes
    gap.1 ≤ right * rosserRealMass true capacity right ∧
      gap.2 ≤ right * rosserRealMass false capacity right := by
  induction primes generalizing capacity with
  | nil =>
    simp [normalizedRosserMeanGap, normalizedRosserFixedGap, rejectedMass, sieveProduct,
      rosserRealMass, continuousFirstRejectionMass_at_one]
    change (∫ _sample : ↥(∅ : Finset ℕ) → ℝ, (0 : ℝ) ∂uniformLabelDraws ∅) ≤ 0
    rw [MeasureTheory.integral_const, smul_zero]
  | cons largest primes ih =>
    obtain ⟨largestAbove, tailOrdered⟩ := List.pairwise_cons.mp ordered
    let coordinates := primes.toFinset
    let grown := ({largest} : Finset ℕ) ∪ coordinates
    let left := (sieveProduct density primes)⁻¹
    let draw := rosserCellLabel left (density largest)
    let labels := rosserUnitFloorLabels density primes coordinates
    have fresh : largest ∉ primes := fun member => (Nat.lt_irrefl _ (largestAbove largest member))
    have disjoint : Disjoint ({largest} : Finset ℕ) coordinates := by
      simpa [coordinates] using fresh
    have actualCoordinates : grown = (largest :: primes).toFinset := by
      simp [grown, coordinates, Finset.singleton_union]
    have tailBounds (p : ℕ) (member : p ∈ primes) := densityBounds p (List.mem_cons_of_mem largest member)
    have tailPositive := sieveProduct_pos (fun p member => (tailBounds p member).2)
    have leftLe : 1 ≤ left := by
      rw [show left = 1 / sieveProduct density primes from (one_div _).symm]
      apply (le_div_iff₀ tailPositive).mpr
      simpa only [one_mul] using sieveProduct_le_one_of_density primes tailBounds
    letI : IsProbabilityMeasure (uniformLabelDraws coordinates) := uniformLabelDraws_probability coordinates
    have step := normalizedRosserMeanGap_actualCell_domination (uniformLabelDraws coordinates)
      density labels (measurable_rosserUnitFloorLabels density primes coordinates) largest primes fresh
      (fun p member => (densityBounds p member).2) (densityBounds largest (by simp)).1 leftLe capacity
      (fun level => ih tailOrdered tailBounds level)
    have jointAt (sample : ℝ × (↥coordinates → ℝ)) :
        normalizedRosserFixedGap density
          (rosserInsertDraw largest draw labels sample) capacity (largest :: primes) =
        normalizedRosserFixedGap density (rosserUnitFloorLabels density (largest :: primes) grown
          (rosserMergeUniformDraw largest coordinates disjoint sample)) capacity (largest :: primes) := by
      apply normalizedRosserFixedGap_congr
      intro p member
      exact (rosserUnitFloorLabels_cons_eq density largestAbove disjoint sample p member).symm
    have exactGap : normalizedRosserMeanGap
        (rosserUnitDraw.prod (uniformLabelDraws coordinates)) density
          (rosserInsertDraw largest draw labels) capacity (largest :: primes) =
        normalizedRosserMeanGap (uniformLabelDraws grown) density
          (rosserUnitFloorLabels density (largest :: primes) grown) capacity (largest :: primes) := by
      unfold normalizedRosserMeanGap
      simp_rw [jointAt]
      congr 1
      · exact integral_rosserMergeUniformDraw largest coordinates disjoint (fun sample =>
          (normalizedRosserFixedGap density (rosserUnitFloorLabels density (largest :: primes) grown sample)
            capacity (largest :: primes)).1)
      · exact integral_rosserMergeUniformDraw largest coordinates disjoint (fun sample =>
          (normalizedRosserFixedGap density (rosserUnitFloorLabels density (largest :: primes) grown sample)
            capacity (largest :: primes)).2)
    have endpoint : left / (1 - density largest) =
        (sieveProduct density (largest :: primes))⁻¹ := by
      simp [left, sieveProduct, div_eq_mul_inv, mul_inv_rev, mul_comm]
    dsimp only at step
    change (normalizedRosserMeanGap _ _ _ _ _).1 ≤ _ ∧
      (normalizedRosserMeanGap _ _ _ _ _).2 ≤ _
    rw [← actualCoordinates, ← exactGap, ← endpoint]
    exact step

#print axioms normalizedRosserMeanGap_all_cells

end

end UnifiedSievePilot
