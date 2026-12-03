import SprintCentralWheelEndpoint
import SprintCentralWheelGridChecks

namespace UnifiedSievePilot

open Finset Real
open scoped Classical

noncomputable section

private theorem centralWheelGrid_window {radius : ℝ} (lower : 200 ≤ radius) (upper : radius ≤ 1000000) :
    ∃ index : ℕ, index < 799 ∧ (centralWheelGrid index : ℝ) ≤ radius ∧
      radius ≤ (centralWheelGrid (index + 1) : ℝ) := by
  have endpoint : radius ≤ (centralWheelGrid (798 + 1) : ℝ) := by
    rw [show (798 + 1 : ℕ) = 799 by decide, centralWheelGrid_last]
    exact_mod_cast upper
  have existsUpper : ∃ index : ℕ, radius ≤ (centralWheelGrid (index + 1) : ℝ) := ⟨798,endpoint⟩
  let index := Nat.find existsUpper
  have indexUpper : index ≤ 798 := Nat.find_min' existsUpper endpoint
  have right : radius ≤ (centralWheelGrid (index + 1) : ℝ) := Nat.find_spec existsUpper
  refine ⟨index, by omega, ?_, right⟩
  cases equation : index with
  | zero => simpa only [centralWheelGrid, Nat.cast_ofNat] using lower
  | succ previous =>
    by_contra! greater
    have notLeast : index ≤ previous := Nat.find_min' existsUpper
      (show radius ≤ (centralWheelGrid (previous + 1) : ℝ) by exact greater.le)
    omega

/-- The first moment bound at every radius required by the actual ordinary
marked Selberg square for L ≥ 90. -/
theorem sprintCentralOrdinaryWheel_mass {radius ceiling : ℝ} (lower : (200 : ℝ) ≤ radius) :
    (∑ m ∈ sprintChordSquareSupport radius ceiling,
      sprintChordSquareCoefficient radius m * sprintChordSquareFactor m) / radius ≤ 0.150175 := by
  by_cases large : (1000000 : ℝ) ≤ radius
  · exact sprintTailOrdinarySquareWheel_mass large
  have positive : 0 < radius := by linarith only [lower]
  obtain ⟨index, inTable, left, right⟩ := centralWheelGrid_window lower (le_of_not_ge large)
  let endpt := centralWheelGrid (index + 1)
  let start := centralWheelGrid index
  have endptPositive : 0 < (endpt : ℝ) := positive.trans_le right
  have estimate := centralWheelMoment_le_endpoint (ceiling := ceiling) positive right
  refine estimate.trans ((div_le_iff₀ (mul_pos endptPositive positive)).mpr ?_)
  have numerical := centralWheelGridCells_verified (show index < 800 by omega)
  change 1000000 * centralWheelMomentNumerator endpt ≤ 150175 * endpt * start at numerical
  have numericReal : (1000000 : ℝ) * (centralWheelMomentNumerator endpt : ℝ) ≤
      (150175 : ℝ) * (endpt : ℝ) * (start : ℝ) := by exact_mod_cast numerical
  have widen := mul_le_mul_of_nonneg_left left (show 0 ≤ (endpt : ℝ) by positivity)
  exact (show (centralWheelMomentNumerator endpt : ℝ) ≤ 0.150175 * ((endpt : ℝ) * (start : ℝ)) by
    linarith only [numericReal]).trans (mul_le_mul_of_nonneg_left widen (by norm_num))

#print axioms sprintCentralOrdinaryWheel_mass

end

end UnifiedSievePilot
