import SprintCentralWheelGrid

namespace UnifiedSievePilot

open Finset Real
open scoped Classical

noncomputable section

private theorem centralWheelWeightedCount {upto : ℕ} :
    (∑ m ∈ centralWheelIndices upto, ((upto : ℝ) - m)) =
      ((upto * centralWheelCount upto - centralWheelIndexSum upto : ℕ) : ℝ) := by
  have bound : centralWheelIndexSum upto ≤ upto * centralWheelCount upto := by
    rw [← (centralWheelPrefix_exact upto).2, ← (centralWheelPrefix_exact upto).1, mul_comm]
    exact (sum_le_sum (fun n member => Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp member).1))).trans_eq
      (by rw [sum_const, nsmul_eq_mul] <;> rfl)
  have count : (centralWheelIndices upto).card = centralWheelCount upto := (centralWheelPrefix_exact upto).1
  have amount : (∑ m ∈ centralWheelIndices upto, m) = centralWheelIndexSum upto := (centralWheelPrefix_exact upto).2
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, ← Nat.cast_sum, count, amount, Nat.cast_sub bound,
    Nat.cast_mul, mul_comm]

set_option maxHeartbeats 700000 in
/-- The numerator at an integer upper endpoint dominates all true squarefree
moments with a smaller real radius, before the radius-squared normalization. -/
theorem centralWheelMoment_le_endpoint {radius ceiling : ℝ} {upto : ℕ}
    (radiusPositive : 0 < radius) (ordered : radius ≤ upto) :
    (∑ m ∈ sprintChordSquareSupport radius ceiling,
      sprintChordSquareCoefficient radius m * sprintChordSquareFactor m) / radius ≤
        (centralWheelMomentNumerator upto : ℝ) / ((upto : ℝ) * radius) := by
  let support := sprintChordSquareSupport radius ceiling
  have endpointPositive : (0 : ℝ) < upto := radiusPositive.trans_le ordered
  have included : support ⊆ centralWheelIndices upto := by
    intro m member
    obtain ⟨inside, _, coprime, _⟩ := mem_filter.mp member
    have bounded : (m : ℝ) ≤ radius := (Nat.le_floor_iff radiusPositive.le).mp
      (Nat.lt_succ_iff.mp (mem_range.mp inside))
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_iff.mpr (Nat.cast_le.mp (bounded.trans ordered))), coprime⟩
  have insideWheel (m : ℕ) (member : m ∈ centralWheelIndices upto) : (m : ℝ) ≤ upto :=
    Nat.cast_le.mpr (Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp member).1))
  have squareBound (m : ℕ) (member : m ∈ support) :
      sprintChordSquareCoefficient radius m * sprintChordSquareFactor m ≤
        ((upto : ℝ) - sprintChordSquareFactor m) / upto := by
    have factorPositive := sprintChordSquareFactor_pos (mem_filter.mp member).2.2.1
    calc
      _ ≤ sprintChordSquareCoefficient (upto : ℝ) m * sprintChordSquareFactor m := by
        unfold sprintChordSquareCoefficient
        exact mul_le_mul_of_nonneg_right
          (sub_le_sub_left (div_le_div_of_nonneg_left zero_le_one radiusPositive ordered) _) factorPositive.le
      _ = _ := by
        unfold sprintChordSquareCoefficient
        field_simp [endpointPositive.ne', factorPositive.ne']
  have gap (m : ℕ) (member : m ∈ support) :
      (upto : ℝ) - sprintChordSquareFactor m ≤ (upto : ℝ) - m +
        2 * ∑ p ∈ m.primeFactors, ((m / p : ℕ) : ℝ) := by
    obtain ⟨_, squarefree, coprime, _⟩ := mem_filter.mp member
    have bound := sprintOrdinarySquareFactor_gap squarefree
      (fun p factor => centralWheelLargePrime coprime factor)
    linarith only [bound]
  have sumBound := sum_le_sum gap
  rw [sum_add_distrib, ← mul_sum] at sumBound
  have first : (∑ m ∈ support, ((upto : ℝ) - m)) ≤
      ((upto * centralWheelCount upto - centralWheelIndexSum upto : ℕ) : ℝ) :=
    (sum_le_sum_of_subset_of_nonneg included (fun m member _ => sub_nonneg.mpr (insideWheel m member))).trans_eq
      centralWheelWeightedCount
  have second : (∑ m ∈ support, ∑ p ∈ m.primeFactors, ((m / p : ℕ) : ℝ)) ≤
      (centralWheelDivisorsBound upto : ℝ) := by
    exact_mod_cast centralWheelDivisors_le included
  have combined : (∑ m ∈ support, ((upto : ℝ) - sprintChordSquareFactor m)) ≤
      (centralWheelMomentNumerator upto : ℝ) := by
    rw [centralWheelMomentNumerator, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    linarith only [sumBound, first, second]
  calc
    _ ≤ ((∑ m ∈ support, ((upto : ℝ) - sprintChordSquareFactor m)) / upto) / radius := by
      apply div_le_div_of_nonneg_right _ radiusPositive.le
      rw [sum_div]
      exact sum_le_sum squareBound
    _ ≤ (centralWheelMomentNumerator upto : ℝ) / ((upto : ℝ) * radius) := by
      rw [div_div]
      exact div_le_div_of_nonneg_right combined (mul_nonneg endpointPositive.le radiusPositive.le)

#print axioms centralWheelMoment_le_endpoint

end

end UnifiedSievePilot
