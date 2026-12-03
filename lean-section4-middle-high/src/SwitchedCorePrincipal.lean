import SwitchedCoreDiagonal
import SwitchedPhysicalAmplitude

namespace UnifiedSievePilot

open Finset Real
open scoped Classical

noncomputable section

/-- The positive prime weight used by the physical switched expansion. -/
def switchedCorePrimeWeight (N : ℕ) (weight : (ℕ × ℕ × ℕ) → ℝ) (t : ℕ × ℕ × ℕ) : ℝ :=
  let length := log (N : ℝ)
  weight t * ((1 - revisedUpperLongWeight length t.1 / 3) *
    revisedUpperLongWeight length t.2.1 * revisedUpperLongWeight length t.2.2) / 4

theorem switchedCorePrimeWeight_nonnegative (N : ℕ) (weight : (ℕ × ℕ × ℕ) → ℝ)
    {t : ℕ × ℕ × ℕ} (nonnegative : 0 ≤ weight t) : 0 ≤ switchedCorePrimeWeight N weight t := by
  have short : 0 ≤ 1 - revisedUpperLongWeight (log (N : ℝ)) t.1 / 3 := by
    linarith only [revisedUpperLongWeight_le_one (log (N : ℝ)) t.1]
  exact div_nonneg (mul_nonneg nonnegative (mul_nonneg
    (mul_nonneg short (revisedUpperLongWeight_nonneg _ _))
    (revisedUpperLongWeight_nonneg _ _))) (by norm_num)

/-- The true conductor-one summand reduces to a single Selberg weight and
the actual short-prime unit gate. -/
theorem switchedCorePacketTerm_diagonal_re {N radius : ℕ} (weight : (ℕ × ℕ × ℕ) → ℝ)
    (factors : Finset ℕ) (eligible : factors ⊆ switchedEligiblePrimes radius) :
    let denominator := fun q : ℕ =>
      switchedDivisorMass (switchedEligiblePrimes radius) radius -
        switchedDivisorMass (switchedEligiblePrimes radius) (radius / q) / ((q : ℝ) - 2)
    (switchedCorePacketTerm N radius weight factors factors ∅ ∅).re =
      ∑ t ∈ switchedAmbientTriples N, switchedCorePrimeWeight N weight t / denominator t.1 ^ 2 *
        (switchedDivisorWeight factors * switchedShortUnitGate N radius t.1 factors) := by
  intro denominator
  unfold switchedCorePacketTerm
  rw [Finset.mul_sum, Complex.re_sum]
  apply sum_congr rfl
  intro t member
  have ordered := (mem_filter.mp member).2.1.le
  simp only [Finset.inter_self, Finset.sdiff_self]
  change (Complex.ofReal (switchedDivisorWeight factors * switchedDivisorWeight factors) *
    (Complex.ofReal (switchedCorePrimeWeight N weight t / denominator t.1 ^ 2) *
      switchedHeadedPacketValue N radius t.1 t.2.1 t.2.2 ∅ factors ∅ ∅)).re = _
  rw [switchedHeadedPacket_diagonal ordered]
  simp only [← Complex.ofReal_mul, Complex.ofReal_re]
  change (switchedDivisorWeight factors * switchedDivisorWeight factors) *
    (switchedCorePrimeWeight N weight t / denominator t.1 ^ 2 *
      ((∏ p ∈ factors, ((p : ℝ) - 2)) * switchedShortUnitGate N radius t.1 factors)) = _
  calc
    _ = switchedCorePrimeWeight N weight t / denominator t.1 ^ 2 *
        (((switchedDivisorWeight factors * switchedDivisorWeight factors) *
          ∏ p ∈ factors, ((p : ℝ) - 2)) * switchedShortUnitGate N radius t.1 factors) := by ring
    _ = _ := by rw [switchedDiagonal_coefficient factors eligible]

set_option maxHeartbeats 600000 in
/-- Upper bound the actual diagonal with its genuine normalized collision
factor. The bound is uniform in the nonnegative prime profile. -/
theorem switchedCoreDiagonal_le_collision {N : ℕ}
    (left : 46.43 ≤ log (N : ℝ)) (right : log (N : ℝ) ≤ 46.67)
    (weight : (ℕ × ℕ × ℕ) → ℝ)
    (weightPositive : ∀ t ∈ switchedAmbientTriples N, 0 ≤ weight t) :
    let radius := ⌊switchedRadius (log (N : ℝ))⌋₊
    let eligible := switchedEligiblePrimes radius
    let indices := switchedDivisorIndices eligible radius
    let mass := switchedDivisorMass eligible radius
    (∑ factors ∈ indices, switchedCorePacketTerm N radius weight factors factors ∅ ∅).re ≤
      ∑ t ∈ switchedAmbientTriples N, switchedCorePrimeWeight N weight t *
        (mass⁻¹ * switchedCollisionFactor radius t.1) := by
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
  obtain ⟨primeTriple, _, shortCut, _, _⟩ := mem_filter.mp member
  have qPrime := (mem_filter.mp (mem_product.mp primeTriple).1).2
  have collision := pilotSwitched_collision_control left right qPrime shortCut
  have lower : 689 ≤ radius := (Nat.le_floor_iff (switchedRadius_pos _).le).mpr
    (switched_pilot_geometry left right).1.le
  have massLower : 2.14905 < mass := switchedPilot_divisorMass_lower lower
  have massPositive : 0 < mass := by linarith only [massLower]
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
  have squaredInverse :
      (denominator t.1)⁻¹ ^ 2 = mass⁻¹ ^ 2 * switchedCollisionFactor radius t.1 := collision.2.1
  have weightNonnegative := switchedCorePrimeWeight_nonnegative N weight (weightPositive t member)
  rw [← Finset.mul_sum]
  calc
    _ ≤ (switchedCorePrimeWeight N weight t / denominator t.1 ^ 2) * mass :=
      mul_le_mul_of_nonneg_left numerator (div_nonneg weightNonnegative (sq_nonneg _))
    _ = _ := by
      rw [div_eq_mul_inv, ← inv_pow, squaredInverse]
      field_simp [massPositive.ne']

#print axioms switchedCorePacketTerm_diagonal_re
#print axioms switchedCoreDiagonal_le_collision

end

end UnifiedSievePilot
