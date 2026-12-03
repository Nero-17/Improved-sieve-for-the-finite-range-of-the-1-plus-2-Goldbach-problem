import SprintTailSwitchedSmoothCore

namespace UnifiedSievePilot

open Finset Real

noncomputable section

/-- Normalizing by the common Selberg mass removes the entire moving
short-prime denominator. The virtual factors cancel exactly. -/
theorem sprintTailSwitched_uniformSquare_eq_pairSum (N radius q p t : ℕ)
    (denominatorNonzero : sprintTailSwitchedDenominator radius q ≠ 0) :
    let indices := switchedDivisorIndices (switchedEligiblePrimes radius) radius
    let mass := switchedDivisorMass (switchedEligiblePrimes radius) radius
    switchedVirtualSurvivalProduct (switchedMissingPrimes N radius).toList *
      sprintTailSwitchedUniformSquare N radius q p t =
      (∑ first ∈ indices, ∑ second ∈ indices,
        switchedDivisorWeight first * switchedDivisorWeight second *
          switchedPairProduct N (q * p * t) radius first second) / mass ^ 2 := by
  intro indices mass
  let den := sprintTailSwitchedDenominator radius q
  let virtual := switchedVirtualSurvivalProduct (switchedMissingPrimes N radius).toList
  let numerator (first second : Finset ℕ) := switchedDivisorWeight first * switchedDivisorWeight second *
    switchedPairProduct N (q * p * t) radius first second
  have virtualNonzero : virtual ≠ 0 := by
    apply (switchedVirtualSurvivalProduct_pos _ ?_).ne'
    intro prime member
    exact (by decide : 2 < 11).trans_le
      (switchedEligiblePrimes_spec (mem_filter.mp (mem_toList.mp member)).1).1
  have normalize : switchedPhysicalSquare N radius q p t =
      ((∑ first ∈ indices, ∑ second ∈ indices, numerator first second) / den ^ 2) / virtual := by
    rw [switchedPhysicalSquare_eq_pairSum]
    congr 1
    simp only [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro first _
    apply Finset.sum_congr rfl
    intro second _
    dsimp [numerator, den, sprintTailSwitchedDenominator]
    ring
  change virtual * (den ^ 2 * switchedPhysicalSquare N radius q p t / mass ^ 2) = _
  rw [normalize]
  let sum := ∑ first ∈ indices, ∑ second ∈ indices, numerator first second
  have cancel : den ^ 2 * (sum / den ^ 2 / virtual) = sum / virtual := by
    field_simp [show den ≠ 0 from denominatorNonzero, virtualNonzero]
  rw [cancel, ← mul_div_assoc, mul_comm virtual, div_mul_cancel₀ _ virtualNonzero]

#print axioms sprintTailSwitched_uniformSquare_eq_pairSum

end

end UnifiedSievePilot
