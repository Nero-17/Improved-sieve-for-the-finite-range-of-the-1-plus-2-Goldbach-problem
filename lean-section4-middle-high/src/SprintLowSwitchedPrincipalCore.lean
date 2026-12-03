import SprintLowSwitchedStructure
import SwitchedPhysicalPrincipal

/-! The switched principal uses the actual restricted divisor mass. -/
namespace UnifiedSievePilot

open Real Finset ChenMiddle.Conversion ChenSections.SectionFourPrincipal ChenSections.MiddleRevised
open scoped Classical

noncomputable section

theorem sprintSwitched_massLower {radius : ℕ} (positive : 0 < radius) :
    1 ≤ switchedDivisorMass (switchedEligiblePrimes radius) radius := by
  let eligible := switchedEligiblePrimes radius
  let indices := switchedDivisorIndices eligible radius
  have empty : (∅ : Finset ℕ) ∈ indices := by
    simp [indices, switchedDivisorIndices, show 1 ≤ radius from positive]
  have nonnegative (factors : Finset ℕ) (member : factors ∈ indices) :
      0 ≤ switchedDivisorWeight factors := by
    have subset : factors ⊆ eligible := mem_powerset.mp (mem_filter.mp member).1
    unfold switchedDivisorWeight
    apply Finset.prod_nonneg
    intro p pMember
    have large : (2 : ℝ) < p := by
      exact_mod_cast ((by decide : 2 < 11).trans_le (switchedEligiblePrimes_spec (subset pMember)).1)
    exact div_nonneg zero_le_one (sub_nonneg.mpr large.le)
  have singleton : ({∅} : Finset (Finset ℕ)) ⊆ indices :=
    singleton_subset_iff.mpr empty
  have bound := sum_le_sum_of_subset_of_nonneg singleton
    (fun factors member _ => nonnegative factors member)
  simpa [switchedDivisorWeight, switchedDivisorMass, indices, eligible] using bound

/-- This factor uses every restricted divisor. The singleton formula from
the original pilot applies only when the restricted radius is below 11. -/
def sprintSwitchedExactCollision (radius short : ℕ) : ℝ :=
  let eligible := switchedEligiblePrimes radius
  let mass := switchedDivisorMass eligible radius
  mass ^ 2 / (mass - switchedDivisorMass eligible (radius / short) / ((short : ℝ) - 2)) ^ 2

def sprintSwitchedPhysicalShorts (length : ℝ) : Finset ℕ :=
  (Finset.range (⌊exp ((17 / 48 : ℝ) * length)⌋₊ + 1)).filter (fun q : ℕ =>
    q.Prime ∧ (3 / 32 : ℝ) * length < log (q : ℝ))

def sprintSwitchedPhysicalLongPrincipal (N : ℕ) : ℝ :=
  let length := log (N : ℝ)
  let radius := ⌊switchedRadius length⌋₊
  let mass := switchedDivisorMass (switchedEligiblePrimes radius) radius
  (∑ q ∈ sprintSwitchedPhysicalShorts length,
    sprintSwitchedExactCollision radius q * switchedPilotLongAtom length (log (q : ℝ)) / (q : ℝ)) /
    mass

set_option maxHeartbeats 600000 in
/-- Upper bound the actual diagonal with its genuine normalized collision
factor. The bound is uniform in the nonnegative prime profile. -/
theorem sprintSwitched_coreDiagonal {N : ℕ}
    (radiusPositive : 0 < ⌊switchedRadius (log (N : ℝ))⌋₊)
    (weight : (ℕ × ℕ × ℕ) → ℝ)
    (weightPositive : ∀ t ∈ switchedAmbientTriples N, 0 ≤ weight t) :
    let radius := ⌊switchedRadius (log (N : ℝ))⌋₊
    let eligible := switchedEligiblePrimes radius
    let indices := switchedDivisorIndices eligible radius
    let mass := switchedDivisorMass eligible radius
    (∑ factors ∈ indices, switchedCorePacketTerm N radius weight factors factors ∅ ∅).re ≤
      ∑ t ∈ switchedAmbientTriples N, switchedCorePrimeWeight N weight t *
        (mass⁻¹ * sprintSwitchedExactCollision radius t.1) := by
  intro radius eligible indices mass
  let denominator := fun q : ℕ =>
    mass - switchedDivisorMass eligible (radius / q) / ((q : ℝ) - 2)
  have diagonalSum :
      (∑ factors ∈ indices, switchedCorePacketTerm N radius weight factors factors ∅ ∅).re =
        ∑ factors ∈ indices, ∑ t ∈ switchedAmbientTriples N,
          switchedCorePrimeWeight N weight t / denominator t.1 ^ 2 *
            (switchedDivisorWeight factors * switchedShortUnitGate N radius t.1 factors) := by
    rw [Complex.re_sum]
    apply sum_congr rfl
    intro factors member
    exact switchedCorePacketTerm_diagonal_re weight factors (mem_powerset.mp (mem_filter.mp member).1)
  rw [diagonalSum, Finset.sum_comm]
  apply sum_le_sum
  intro t member
  have massPositive : 0 < mass :=
    (by norm_num : (0 : ℝ) < 1).trans_le (sprintSwitched_massLower radiusPositive)
  have numerator :
      (∑ factors ∈ indices, switchedDivisorWeight factors * switchedShortUnitGate N radius t.1 factors) ≤ mass := by
    apply sum_le_sum
    intro factors member
    have memberSupports : factors ⊆ eligible := mem_powerset.mp (mem_filter.mp member).1
    have weightNonnegative : 0 ≤ switchedDivisorWeight factors := by
      unfold switchedDivisorWeight
      apply prod_nonneg
      intro p belongs
      have pLower := (switchedEligiblePrimes_spec (memberSupports belongs)).1
      have large : (2 : ℝ) < p := by exact_mod_cast (show 2 < p by omega)
      exact div_nonneg zero_le_one (sub_nonneg.mpr large.le)
    simpa only [mul_one] using mul_le_mul_of_nonneg_left
      (switchedShortUnitGate_bounds N radius t.1 factors).2 weightNonnegative
  have weightNonnegative := switchedCorePrimeWeight_nonnegative N weight (weightPositive t member)
  rw [← Finset.mul_sum]
  calc
    _ ≤ (switchedCorePrimeWeight N weight t / denominator t.1 ^ 2) * mass :=
      mul_le_mul_of_nonneg_left numerator (div_nonneg weightNonnegative (sq_nonneg _))
    _ = _ := by
      unfold sprintSwitchedExactCollision
      change switchedCorePrimeWeight N weight t / denominator t.1 ^ 2 * mass =
        switchedCorePrimeWeight N weight t * (mass⁻¹ * (mass ^ 2 / denominator t.1 ^ 2))
      have cancel : mass⁻¹ * mass ^ 2 = mass := by
        rw [sq, ← mul_assoc, inv_mul_cancel₀ massPositive.ne', one_mul]
      simp only [div_eq_mul_inv]
      rw [← mul_assoc mass⁻¹ (mass ^ 2), cancel]
      ring

#print axioms sprintSwitched_coreDiagonal

end

end UnifiedSievePilot
