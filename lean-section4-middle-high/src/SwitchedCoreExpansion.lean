import SwitchedPairExpansion
import SwitchedBudgetAssembly
import SwitchedMellinProfile

namespace UnifiedSievePilot

open Finset Real ChenMiddle.Conversion
open scoped Classical

noncomputable section

def switchedCoreWithWeight (N radius : ℕ) (weight : (ℕ × ℕ × ℕ) → ℝ) : ℝ :=
  let length := log (N : ℝ)
  switchedVirtualSurvivalProduct (switchedMissingPrimes N radius).toList *
    ∑ t ∈ switchedAmbientTriples N,
      (weight t *
        ((1 - revisedUpperLongWeight length t.1 / 3) * revisedUpperLongWeight length t.2.1 *
          revisedUpperLongWeight length t.2.2 * switchedHeadIndicator N (N - t.1 * t.2.1 * t.2.2)) / 4) *
        switchedPhysicalSquare N radius t.1 t.2.1 t.2.2

theorem switchedCoreScore_eq_weighted (N radius : ℕ) :
    switchedCoreScore N radius =
      switchedCoreWithWeight N radius (fun t => quadraticPrimeWeight N (N - t.1 * t.2.1 * t.2.2)) := by
  unfold switchedCoreScore switchedAmbientScore switchedCoreWithWeight
  rw [Finset.sum_mul, Finset.mul_sum]
  apply sum_congr rfl
  intro t _
  unfold switchedOrderedSummand
  ring

/-- Replace the positive physical square's weight by the polynomial profile
before decomposing the square into signed character contributions. -/
theorem switchedCoreScore_le_MellinWeighted {N radius : ℕ} (positive : 0 < log (N : ℝ)) :
    switchedCoreScore N radius ≤ switchedCoreWithWeight N radius (fun t =>
      log (N : ℝ) * quadraticProfile (log (N : ℝ)) 4 (((t.1 * t.2.1 * t.2.2 : ℕ) : ℝ) / N)) := by
  rw [switchedCoreScore_eq_weighted]
  unfold switchedCoreWithWeight
  apply mul_le_mul_of_nonneg_left
  · apply sum_le_sum
    intro t member
    obtain ⟨product, small, _, _, _⟩ := mem_filter.mp member
    obtain ⟨q, longFactors⟩ := mem_product.mp product
    obtain ⟨r, s⟩ := mem_product.mp longFactors
    have productPositive : 0 < t.1 * t.2.1 * t.2.2 :=
      Nat.mul_pos (Nat.mul_pos (mem_filter.mp q).2.pos (mem_filter.mp r).2.pos) (mem_filter.mp s).2.pos
    have weight := quadraticPrimeWeight_complement_le_MellinProfile productPositive small positive
    have shortNonnegative : 0 ≤ 1 - revisedUpperLongWeight (log (N : ℝ)) t.1 / 3 := by
      linarith only [revisedUpperLongWeight_le_one (log (N : ℝ)) t.1]
    have headNonnegative : 0 ≤ switchedHeadIndicator N (N - t.1 * t.2.1 * t.2.2) := by
      unfold switchedHeadIndicator
      split <;> norm_num
    apply mul_le_mul_of_nonneg_right _ (switchedPhysicalSquare_nonnegative _ _ _ _ _)
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact mul_le_mul_of_nonneg_right weight
      (mul_nonneg (mul_nonneg (mul_nonneg shortNonnegative (revisedUpperLongWeight_nonneg _ _))
        (revisedUpperLongWeight_nonneg _ _)) headNonnegative)
  · apply (switchedVirtualSurvivalProduct_pos _ ?_).le
    intro p member
    have eligible := (mem_filter.mp (Finset.mem_toList.mp member)).1
    exact (by decide : 2 < 11).trans_le (switchedEligiblePrimes_spec eligible).1

/-- The true switched core is the finite ordered prime sum of exact pairs
of squarefree Selberg indices. The virtual normalization cancels exactly. -/
theorem switchedCoreWithWeight_eq_pairExpansion (N radius : ℕ) (weight : (ℕ × ℕ × ℕ) → ℝ) :
    let length := log (N : ℝ)
    let eligible := switchedEligiblePrimes radius
    let indices := switchedDivisorIndices eligible radius
    let denominator := fun q : ℕ =>
      switchedDivisorMass eligible radius - switchedDivisorMass eligible (radius / q) / ((q : ℝ) - 2)
    switchedCoreWithWeight N radius weight =
      ∑ t ∈ switchedAmbientTriples N,
        let input := t.1 * t.2.1 * t.2.2
        (weight t *
          ((1 - revisedUpperLongWeight length t.1 / 3) * revisedUpperLongWeight length t.2.1 *
            revisedUpperLongWeight length t.2.2 * switchedHeadIndicator N (N - input)) / 4) *
          ∑ first ∈ indices, ∑ second ∈ indices,
            (switchedDivisorWeight first * switchedDivisorWeight second / (denominator t.1) ^ 2) *
              switchedPairProduct N input radius first second := by
  intro length eligible indices denominator
  let missing := (switchedMissingPrimes N radius).toList
  let survival := switchedVirtualSurvivalProduct missing
  have survivalPositive : 0 < survival := by
    apply switchedVirtualSurvivalProduct_pos
    intro p member
    have eligibleMember := (mem_filter.mp (Finset.mem_toList.mp member)).1
    exact (by decide : 2 < 11).trans_le (switchedEligiblePrimes_spec eligibleMember).1
  unfold switchedCoreWithWeight
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro t _
  let input := t.1 * t.2.1 * t.2.2
  let pairSum :=
    ∑ first ∈ indices, ∑ second ∈ indices,
      (switchedDivisorWeight first * switchedDivisorWeight second / (denominator t.1) ^ 2) *
        switchedPairProduct N input radius first second
  have square :
      switchedPhysicalSquare N radius t.1 t.2.1 t.2.2 = pairSum / survival :=
    switchedPhysicalSquare_eq_pairSum N radius t.1 t.2.1 t.2.2
  change survival * ((weight t *
      ((1 - revisedUpperLongWeight length t.1 / 3) * revisedUpperLongWeight length t.2.1 *
        revisedUpperLongWeight length t.2.2 * switchedHeadIndicator N (N - input)) / 4) *
        switchedPhysicalSquare N radius t.1 t.2.1 t.2.2) =
    (weight t *
      ((1 - revisedUpperLongWeight length t.1 / 3) * revisedUpperLongWeight length t.2.1 *
        revisedUpperLongWeight length t.2.2 * switchedHeadIndicator N (N - input)) / 4) * pairSum
  rw [square]
  calc
    _ = (weight t *
        ((1 - revisedUpperLongWeight length t.1 / 3) * revisedUpperLongWeight length t.2.1 *
          revisedUpperLongWeight length t.2.2 * switchedHeadIndicator N (N - input)) / 4) *
        ((pairSum / survival) * survival) := by ring
    _ = _ := by rw [div_mul_cancel₀ _ survivalPositive.ne']

#print axioms switchedCoreScore_le_MellinWeighted
#print axioms switchedCoreWithWeight_eq_pairExpansion

end

end UnifiedSievePilot
