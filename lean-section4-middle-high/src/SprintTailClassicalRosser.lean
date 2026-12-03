import SprintRosserContinuous
import ChenSections.UpperMassProofComparison

namespace UnifiedSievePilot

open ChenSections.UpperMassProof Chen.LinearSieve MeasureTheory Set
open scoped Classical ENNReal

noncomputable section

open private termComparison from ChenSections.UpperMassProofComparison

private theorem rosserTestValue_eq_classical {rank : ℕ} (labels : Fin (rank + 1) → ℝ)
    (position : Fin (rank + 1)) : rosserTestValue labels position = prefixTest labels position := by
  have support : Finset.Iic position = insert position (Finset.univ.filter (· < position)) := by
    ext index
    simp [le_iff_eq_or_lt]
  unfold rosserTestValue prefixTest
  rw [support, Finset.sum_insert (by simp), Finset.sum_filter]
  ring

/-- Pass from the bounded physical continuum to the unrestricted classical
geometric integral at the same rejection rank and same level. -/
theorem continuousFirstRejectionAtRank_le_classical {phase : Bool} {rank : ℕ}
    {level floor : ℝ} (floorPositive : 0 < floor)
    (oneLe : 1 ≤ level) (needTwo : rank % 2 = 1 → 2 ≤ level) :
    continuousFirstRejectionAtRank phase rank level floor 1 ≤
      ENNReal.ofReal (rosserContinuousTerm (rank + 1) level) := by
  unfold continuousFirstRejectionAtRank
  have included : continuousFirstRejectionDomain phase rank level floor 1 ⊆
      firstRejection rank level ∩ orderedSimplex rank := by
    intro labels member
    obtain ⟨bounds, decreasing, earlier, tested, failed⟩ := member
    refine ⟨firstRejection_iff.mpr ⟨?_, ?_⟩,
      ⟨decreasing.antitone, fun i => floorPositive.trans_le (bounds i).1, fun i => (bounds i).2.le⟩⟩
    · rwa [← rosserTestValue_eq_classical]
    · intro position prior sameParity
      rw [← rosserTestValue_eq_classical]
      exact earlier position prior (by
        unfold rosserLevelTested at tested ⊢
        rwa [sameParity])
  refine (lintegral_mono_set included).trans ?_
  rw [← lintegral_indicator ((measurable_firstRejection _ _).inter (measurable_orderedSimplex _))]
  exact termComparison rank level ⟨oneLe, needTwo⟩

private theorem continuousFirstRejectionAtRank_zero_of_untested {phase : Bool} {rank : ℕ}
    (level floor : ℝ) (untested : ¬rosserLevelTested phase rank) :
    continuousFirstRejectionAtRank phase rank level floor 1 = 0 := by
  have empty : continuousFirstRejectionDomain phase rank level floor 1 = ∅ := by
    ext labels
    simp [continuousFirstRejectionDomain, untested]
  simp [continuousFirstRejectionAtRank, empty]

/-- The physical continuum's odd first-rejection mass is bounded by the
calibrated upper linear sieve, uniformly in the physical lower cutoff. -/
theorem continuousFirstRejectionMass_upper_linearSieve {level floor : ℝ}
    (floorPositive : 0 < floor) (levelLarge : 1 < level) :
    (continuousFirstRejectionMass true level floor 1).toReal ≤ upperLinearSieveFunction level - 1 := by
  have untested (index : ℕ) :
      continuousFirstRejectionAtRank true (2 * index + 1) level floor 1 = 0 := by
    apply continuousFirstRejectionAtRank_zero_of_untested
    simp [rosserLevelTested]
  have summableUpper := summable_odd_rosserContinuousTerm level levelLarge
  have termsNonnegative (index : ℕ) := rosserContinuousTerm_nonneg (2 * index + 1) level (by linarith)
  have bounded : continuousFirstRejectionMass true level floor 1 ≤ ENNReal.ofReal (upperContinuousError level) := by
    unfold continuousFirstRejectionMass
    rw [← tsum_even_add_odd CompleteLattice.summable CompleteLattice.summable]
    simp_rw [untested, tsum_zero, add_zero]
    refine (tsum_le_tsum (fun index => continuousFirstRejectionAtRank_le_classical floorPositive
      levelLarge.le (by omega))).trans_eq ?_
    exact (ENNReal.ofReal_tsum_of_nonneg termsNonnegative summableUpper).symm
  have errorNonnegative := (upperContinuousError_bounds level levelLarge).1
  have realBound := ENNReal.toReal_mono ENNReal.ofReal_ne_top bounded
  rw [ENNReal.toReal_ofReal errorNonnegative] at realBound
  simpa [upperLinearSieveFunction] using realBound

/-- The physical continuum's even first-rejection mass is bounded by the
calibrated lower linear sieve, uniformly in the physical lower cutoff. -/
theorem continuousFirstRejectionMass_lower_linearSieve {level floor : ℝ}
    (floorPositive : 0 < floor) (levelLarge : 2 ≤ level) :
    (continuousFirstRejectionMass false level floor 1).toReal ≤ 1 - lowerLinearSieveFunction level := by
  have untested (index : ℕ) :
      continuousFirstRejectionAtRank false (2 * index) level floor 1 = 0 := by
    apply continuousFirstRejectionAtRank_zero_of_untested
    simp [rosserLevelTested]
  have summableLower := summable_even_rosserContinuousTerm level levelLarge
  have termsNonnegative (index : ℕ) := rosserContinuousTerm_nonneg (2 * index + 2) level (by linarith)
  have bounded : continuousFirstRejectionMass false level floor 1 ≤ ENNReal.ofReal (lowerContinuousError level) := by
    unfold continuousFirstRejectionMass
    rw [← tsum_even_add_odd CompleteLattice.summable CompleteLattice.summable]
    simp_rw [untested, tsum_zero, zero_add]
    refine (tsum_le_tsum (fun index => continuousFirstRejectionAtRank_le_classical floorPositive
      (by linarith) (fun _ => levelLarge))).trans_eq ?_
    exact (ENNReal.ofReal_tsum_of_nonneg termsNonnegative summableLower).symm
  have errorNonnegative := (lowerContinuousError_bounds level levelLarge).1
  have realBound := ENNReal.toReal_mono ENNReal.ofReal_ne_top bounded
  rw [ENNReal.toReal_ofReal errorNonnegative] at realBound
  simpa [lowerLinearSieveFunction] using realBound

#print axioms continuousFirstRejectionAtRank_le_classical
#print axioms continuousFirstRejectionMass_upper_linearSieve
#print axioms continuousFirstRejectionMass_lower_linearSieve

end

end UnifiedSievePilot
