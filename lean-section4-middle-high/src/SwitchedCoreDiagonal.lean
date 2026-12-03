import SwitchedCoreFubini

namespace UnifiedSievePilot

open Finset Real ChenSections.PrimitiveCharacters
open scoped Classical

noncomputable section

private theorem switched_diagonal_term {ι R : Type*} [DecidableEq ι] [AddCommMonoid R]
    (indices heads : Finset ι) (selected : ι → ι → Finset ι) (empty : ι)
    (headMember : empty ∈ heads) (selectedMember : ∀ first ∈ indices, empty ∈ selected first first)
    (packet : ι → ι → ι → ι → R) :
    (∑ first ∈ indices, ∑ second ∈ indices, ∑ head ∈ heads, ∑ choice ∈ selected first second,
      packet first second head choice) =
    (∑ first ∈ indices, packet first first empty empty) +
      ∑ first ∈ indices, ∑ second ∈ indices, ∑ head ∈ heads, ∑ choice ∈ selected first second,
        if second = first ∧ head = empty ∧ choice = empty then 0 else packet first second head choice := by
  have splitPacket (first second head choice : ι) :
      packet first second head choice =
          (if second = first ∧ head = empty ∧ choice = empty then packet first second head choice else 0) +
          (if second = first ∧ head = empty ∧ choice = empty then 0 else packet first second head choice) := by
    by_cases diagonal : second = first ∧ head = empty ∧ choice = empty <;> simp [diagonal]
  have separated :
      (∑ first ∈ indices, ∑ second ∈ indices, ∑ head ∈ heads, ∑ choice ∈ selected first second,
        packet first second head choice) =
      ∑ first ∈ indices, ∑ second ∈ indices, ∑ head ∈ heads, ∑ choice ∈ selected first second,
        ((if second = first ∧ head = empty ∧ choice = empty then packet first second head choice else 0) +
          (if second = first ∧ head = empty ∧ choice = empty then 0 else packet first second head choice)) := by
    apply sum_congr rfl
    intro first _
    apply sum_congr rfl
    intro second _
    apply sum_congr rfl
    intro head _
    apply sum_congr rfl
    intro choice _
    exact splitPacket first second head choice
  rw [separated]
  simp_rw [Finset.sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro first firstMember
  rw [Finset.sum_eq_single first]
  · simp only [true_and]
    rw [Finset.sum_eq_single empty]
    · simp [Finset.sum_ite_eq', selectedMember first firstMember]
    · intro head _ different
      simp [different]
    · intro absent
      exact (absent headMember).elim
  · intro second _ different
    simp [different]
  · intro absent
    exact (absent firstMember).elim

/-- A diagonal physical packet has conductor one. Its short factor is the
actual unit gate of that divisor, including primes omitted from the sieve. -/
theorem switchedHeadedPacket_diagonal {N radius short r s : ℕ}
    (ordered : short * r * s ≤ N) (factors : Finset ℕ) :
    switchedHeadedPacketValue N radius short r s ∅ factors ∅ ∅ =
      Complex.ofReal ((∏ p ∈ factors, ((p : ℝ) - 2)) *
        switchedShortUnitGate N radius short factors) := by
  have characterSum :
      (∑ χ ∈ primitiveFamily (1 : ℕ), star (χ N) * χ (short * r * s)) = 1 := by
    have oneCharacter : primitiveFamily 1 = {1} := by
      ext χ
      simp only [primitiveFamily, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · exact fun _ => Subsingleton.elim _ _
      · rintro rfl
        rw [DirichletCharacter.isPrimitive_def, DirichletCharacter.conductor_one]
    rw [oneCharacter, Finset.sum_singleton]
    rw [Subsingleton.elim (N : ZMod 1) 1,
      Subsingleton.elim ((short : ZMod 1) * r * s) 1, map_one, star_one, one_mul]
  simp only [switchedHeadedPacketValue, Finset.empty_union, Finset.prod_empty, Finset.card_empty,
    Finset.sdiff_empty, pow_zero, Finset.notMem_empty, false_implies, implies_true, ite_true, mul_one,
    switchedDivisorWeight, one_mul]
  change Complex.ofReal (_ * switchedShortUnitGate N radius short factors) *
    (∑ χ ∈ primitiveFamily (1 : ℕ), star (χ N) * χ (short * r * s)) = _
  rw [characterSum, mul_one]

theorem switchedDiagonal_coefficient {radius : ℕ} (factors : Finset ℕ)
    (eligible : factors ⊆ switchedEligiblePrimes radius) :
    (switchedDivisorWeight factors * switchedDivisorWeight factors) *
      (∏ p ∈ factors, ((p : ℝ) - 2)) = switchedDivisorWeight factors := by
  unfold switchedDivisorWeight
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  apply prod_congr rfl
  intro p member
  have pLower := (switchedEligiblePrimes_spec (eligible member)).1
  have positive : (2 : ℝ) < p := by exact_mod_cast (show 2 < p by omega)
  have nonzero : (p : ℝ) - 2 ≠ 0 := sub_ne_zero.mpr positive.ne'
  field_simp

def switchedCorePacketTerm (N radius : ℕ) (weight : (ℕ × ℕ × ℕ) → ℝ)
    (first second head selected : Finset ℕ) : ℂ :=
  Complex.ofReal (switchedDivisorWeight first * switchedDivisorWeight second) *
    ∑ t ∈ switchedAmbientTriples N,
      let length := log (N : ℝ)
      let eligible := switchedEligiblePrimes radius
      let denominator := switchedDivisorMass eligible radius -
        switchedDivisorMass eligible (radius / t.1) / ((t.1 : ℝ) - 2)
      Complex.ofReal (weight t * ((1 - revisedUpperLongWeight length t.1 / 3) *
        revisedUpperLongWeight length t.2.1 * revisedUpperLongWeight length t.2.2) / 4 /
        denominator ^ 2) *
        switchedHeadedPacketValue N radius t.1 t.2.1 t.2.2 head (first ∩ second)
          selected ((first \ second) ∪ (second \ first))

set_option maxHeartbeats 550000 in
/-- Separate the exact conductor-one contribution from all other physical
packets. Both terms use the same ordered prime sum and moving amplitude. -/
theorem switchedCoreWithWeight_eq_diagonal_and_spectrum {N : ℕ}
    (left : 46.43 ≤ log (N : ℝ)) (right : log (N : ℝ) ≤ 46.67)
    (weight : (ℕ × ℕ × ℕ) → ℝ) :
    let radius := ⌊switchedRadius (log (N : ℝ))⌋₊
    let indices := switchedDivisorIndices (switchedEligiblePrimes radius) radius
    let packet := switchedCorePacketTerm N radius weight
    Complex.ofReal (switchedCoreWithWeight N radius weight) =
      Complex.ofReal (ordinaryHeadVolume N) *
        ((∑ first ∈ indices, packet first first ∅ ∅) +
          ∑ first ∈ indices, ∑ second ∈ indices, ∑ head ∈ (switchedActiveHead N).powerset,
            ∑ selected ∈ (first ∩ second).powerset,
              if second = first ∧ head = ∅ ∧ selected = ∅ then 0
                else packet first second head selected) := by
  intro radius indices packet
  have diagonal := switched_diagonal_term indices (switchedActiveHead N).powerset
    (fun first second => (first ∩ second).powerset) ∅ (by simp) (by simp) packet
  apply Eq.trans (switchedCoreWithWeight_eq_packetSums left right weight)
  refine Eq.trans ?_ (congrArg (Complex.ofReal (ordinaryHeadVolume N) * ·) diagonal)
  apply congrArg (Complex.ofReal (ordinaryHeadVolume N) * ·)
  apply sum_congr rfl
  intro first _
  apply sum_congr rfl
  intro second _
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro head _
  rw [Finset.mul_sum]
  rfl

#print axioms switchedCoreWithWeight_eq_diagonal_and_spectrum
#print axioms switchedHeadedPacket_diagonal
#print axioms switchedDiagonal_coefficient

end

end UnifiedSievePilot
