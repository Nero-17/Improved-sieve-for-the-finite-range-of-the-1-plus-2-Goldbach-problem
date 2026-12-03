import SprintCentralOrdinaryEarlyAPRegroup
import SprintCentralOrdinaryEarlyAPEachBlock
import SprintCentralOrdinaryEarlyAPRawCount
import SprintCentralOrdinaryEarlyAPUntested

namespace UnifiedSievePilot

open Finset Real ChenSections
open scoped Classical BigOperators

noncomputable section

/-- Separate finite-pruning and untested-word costs for the initial interval. -/
def centralEarlyAPResidual (N : ℕ) : ℝ :=
  let length := log (N : ℝ)
  (exp (0.477 * length) + 1) * tailDistributionSecondaryUnit length +
    centralEarlyUntestedRate N * (24 * exp ((21 / 80) * length))

set_option maxHeartbeats 2000000 in
/-- The actual physical root and marked error at a fixed draw are bounded
by the three main count envelopes and the jointly distinct raw secondary count. -/
theorem centralEarlyAPAbsolutePointwise [GeneralizedRiemannHypothesis] {N : ℕ}
    (lower : 90 ≤ log (N : ℝ)) (upper : log (N : ℝ) ≤ 108) (even : Even N)
    (points : ↥(ordinaryPrimePrefix ⌊exp ((3 / 32) * log (N : ℝ))⌋₊) → ℝ)
    (unit : ∀ p, 0 ≤ sieveSample _ points p ∧ sieveSample _ points p ≤ 1) :
    let coordinates := ordinaryPrimePrefix ⌊exp ((3 / 32) * log (N : ℝ))⌋₊
    |centralLateAPRootPoint N points| + (∑ mark ∈ ordinaryPrunedLowMarkIndices N, |centralLateAPMarkedPoint N mark points|) / 2 ≤
      (5 / 2 : ℝ) * centralEarlyAPMainRate N *
        (∑ last ∈ coordinates, tailDistributionAllCount N last (sieveSample coordinates points) *
          sprintTailTerminalChildMass (tailLastPrimeChildren last)) +
      centralEarlyAPResidual N := by
  dsimp only
  let length := log (N : ℝ)
  let coordinates := ordinaryPrimePrefix ⌊exp ((3 / 32) * length)⌋₊
  let sample := sieveSample coordinates points
  let marks := ordinaryPrunedLowMarkIndices N
  let blocks := fun mark => (tailDistributionPhysicalBlockList N mark sample).toFinset
  let value := fun mark => tailDistributionBlockError N mark ordinaryPilotPruningBases
  let rate := (5 / 2 : ℝ) * centralEarlyAPMainRate N
  let unitSecondary := tailDistributionSecondaryUnit length
  let secondary := fun block : List ℕ × List ℕ => ((block.2.length : ℝ) + 1) * unitSecondary
  let mass := fun r => sprintTailTerminalChildMass (tailLastPrimeChildren r)
  let primary := fun r => rate * mass r
  let row := fun mark => ∑ block ∈ blocks mark, value mark block
  let count := fun mark r => ((tailDistributionPreviousFiber N mark r sample).card : ℝ)
  have rowBound (mark : ℕ) (eligible : mark = 1 ∨ mark ∈ marks) : |row mark| ≤
      (∑ last ∈ coordinates, count mark last * primary last) + ∑ block ∈ blocks mark, secondary block := by
    have markPositive : 0 < mark := by
      rcases eligible with rfl | exterior
      · decide
      · exact (tail_distribution_lowMark_support exterior).1.pos
    exact centralEarly_blockChargeSum lower upper markPositive sample unit (value mark) secondary primary
      (fun block member => centralEarly_eachBlock_bound lower upper even eligible sample unit member)
  have markedBound : (∑ mark ∈ marks, |row mark|) ≤
      ∑ mark ∈ marks, ((∑ last ∈ coordinates, count mark last * primary last) +
        ∑ block ∈ blocks mark, secondary block) :=
    sum_le_sum (fun mark member => rowBound mark (Or.inr member))
  have markedTranspose : (∑ mark ∈ marks, ∑ last ∈ coordinates, count mark last * primary last) =
      ∑ last ∈ coordinates, ((tailDistributionMarkedFiber N last sample).card : ℝ) * primary last := by
    rw [sum_comm]
    apply sum_congr rfl
    intro last _
    rw [← sum_mul, tailDistributionMarkedFiber_card, Nat.cast_sum]
    congr 1
    apply sum_congr rfl
    intro mark _
    unfold count
    exact_mod_cast tailDistributionPreviousFiber_card N mark last sample
  rw [sum_add_distrib, markedTranspose] at markedBound
  have lengthNonnegative : 0 ≤ log (N : ℝ) := by linarith only [lower]
  have secondaryNonnegative : 0 ≤ unitSecondary := by unfold unitSecondary tailDistributionSecondaryUnit; positivity
  have baselineCap := centralEarly_absoluteUntested_price lower
  have secondCount := centralEarly_secondary_count lower upper sample unit
  have secondaryTotal : (∑ block ∈ blocks 1, secondary block) +
      (∑ mark ∈ marks, ∑ block ∈ blocks mark, secondary block) / 2 ≤
      (exp (0.477 * length) + 1) * tailDistributionSecondaryUnit length := by
    unfold secondary
    simp_rw [← sum_mul]
    have scaled := mul_le_mul_of_nonneg_right secondCount secondaryNonnegative
    convert scaled using 1 <;> simp only [marks, blocks, unitSecondary, tailDistributionSecondaryUnit, length] <;> ring
  have primaryEq : (∑ last ∈ coordinates, count 1 last * primary last) +
      (∑ last ∈ coordinates, ((tailDistributionMarkedFiber N last sample).card : ℝ) * primary last) / 2 =
        rate * (∑ last ∈ coordinates, tailDistributionAllCount N last sample * mass last) := by
    rw [sum_div, ← sum_add_distrib, mul_sum]
    exact sum_congr rfl (fun last _ => by unfold count primary tailDistributionAllCount; ring)
  rw [centralLateAPRootPoint_eq_entries N points]
  rw [sum_congr rfl (fun mark member => congrArg abs (centralLateAPMarkedPoint_eq_entries N mark points member))]
  change |centralLateAPRootUntested N + row 1| +
    (∑ mark ∈ marks, |ordinaryHeadAPError N mark ordinaryPilotPruningBases + row mark|) / 2 ≤ _
  calc
    _ ≤ (|centralLateAPRootUntested N| +
        (∑ mark ∈ marks, |ordinaryHeadAPError N mark ordinaryPilotPruningBases|) / 2) +
        |row 1| + (∑ mark ∈ marks, |row mark|) / 2 := by
      have marked : (∑ mark ∈ marks, |ordinaryHeadAPError N mark ordinaryPilotPruningBases + row mark|) ≤
          (∑ mark ∈ marks, |ordinaryHeadAPError N mark ordinaryPilotPruningBases|) +
          (∑ mark ∈ marks, |row mark|) := by
        rw [← sum_add_distrib]
        exact sum_le_sum (fun mark _ => abs_add_le _ _)
      have bound := add_le_add (abs_add_le (centralLateAPRootUntested N) (row 1))
        (div_le_div_of_nonneg_right marked (by norm_num : (0 : ℝ) ≤ 2))
      calc
        _ ≤ _ := bound
        _ = _ := by ring
    _ ≤ centralEarlyUntestedRate N * (24 * exp ((21 / 80) * length)) +
        ((∑ last ∈ coordinates, count 1 last * primary last) + ∑ block ∈ blocks 1, secondary block) +
        ((∑ last ∈ coordinates, ((tailDistributionMarkedFiber N last sample).card : ℝ) * primary last) +
          ∑ mark ∈ marks, ∑ block ∈ blocks mark, secondary block) / 2 :=
      add_le_add (add_le_add baselineCap (rowBound 1 (Or.inl rfl)))
        (div_le_div_of_nonneg_right markedBound (by norm_num))
    _ = rate * (∑ last ∈ coordinates, tailDistributionAllCount N last sample * mass last) +
          ((∑ block ∈ blocks 1, secondary block) +
            (∑ mark ∈ marks, ∑ block ∈ blocks mark, secondary block) / 2) +
          centralEarlyUntestedRate N * (24 * exp ((21 / 80) * length)) := by
      rw [← primaryEq]
      ring
    _ ≤ rate * (∑ last ∈ coordinates, tailDistributionAllCount N last sample * mass last) +
          (exp (0.477 * length) + 1) * tailDistributionSecondaryUnit length +
          centralEarlyUntestedRate N * (24 * exp ((21 / 80) * length)) :=
      add_le_add (add_le_add le_rfl secondaryTotal) le_rfl
    _ = _ := by unfold centralEarlyAPResidual length; ring

#print axioms centralEarlyAPAbsolutePointwise

end
end UnifiedSievePilot


