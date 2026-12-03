import SprintTailDistributionMainCount
import SprintTailDistributionEachBlock
import SprintTailDistributionSecondarySupport
import SprintTailTerminalCombinedPrice

namespace UnifiedSievePilot

open Finset Real ChenSections MeasureTheory
open scoped Classical BigOperators

noncomputable section

set_option maxHeartbeats 2000000 in
/-- The actual physical root and marked error at a fixed draw are bounded
by the three main count envelopes and the jointly distinct raw secondary count. -/
theorem tailDistributionPointwiseEnvelope [GeneralizedRiemannHypothesis] {N : ℕ}
    (tail : 280 ≤ log (N : ℝ)) (even : Even N)
    (points : ↥(ordinaryPrimePrefix ⌊exp ((3 / 32) * log (N : ℝ))⌋₊) → ℝ)
    (unit : ∀ p, 0 ≤ sieveSample _ points p ∧ sieveSample _ points p ≤ 1) :
    let coordinates := ordinaryPrimePrefix ⌊exp ((3 / 32) * log (N : ℝ))⌋₊
    |tailSignedRosserAPPoint N ∅ points| ≤
      sprintTailTerminalMainPrice N (tailDistributionFiniteMass coordinates points) +
        sprintTailTerminalSecondaryPrice (log (N : ℝ)) := by
  dsimp only
  let length := log (N : ℝ)
  let coordinates := ordinaryPrimePrefix ⌊exp ((3 / 32) * length)⌋₊
  let sample := sieveSample coordinates points
  let marks := ordinaryPrunedLowMarkIndices N
  let blocks := fun mark => (tailDistributionPhysicalBlockList N mark sample).toFinset
  let value := fun mark => tailDistributionBlockError N mark (∅ : Finset ℕ)
  let rate := (5 / 2 : ℝ) * tailDistributionMainRate N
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
    exact tailDistributionBlockChargeSum tail markPositive sample unit (value mark) secondary primary
      (fun block member => tailDistributionEachBlock_bound tail even eligible sample unit member)
  have markedBound : |∑ mark ∈ marks, row mark| ≤
      ∑ mark ∈ marks, ((∑ last ∈ coordinates, count mark last * primary last) +
        ∑ block ∈ blocks mark, secondary block) :=
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun mark member => rowBound mark (Or.inr member)))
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
  have lengthNonnegative : 0 ≤ log (N : ℝ) := by linarith only [tail]
  have rateNonnegative : 0 ≤ rate := by unfold rate tailDistributionMainRate; positivity
  have secondaryNonnegative : 0 ≤ unitSecondary := by unfold unitSecondary tailDistributionSecondaryUnit; positivity
  have baseline := tail_distribution_untested_price tail
  have baselineCap : |tailDistributionUntested N ∅| ≤ rate * (24 * exp ((21 / 80) * length)) := by
    refine baseline.trans ?_
    unfold rate
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have nonnegative : 0 ≤ tailDistributionMainRate N := by unfold tailDistributionMainRate; positivity
    linarith only [nonnegative]
  have secondCount := tailDistributionSecondary_count_actual tail sample unit
  have secondaryTotal : (∑ block ∈ blocks 1, secondary block) +
      (∑ mark ∈ marks, ∑ block ∈ blocks mark, secondary block) / 2 ≤
      sprintTailTerminalSecondaryPrice length := by
    unfold secondary
    simp_rw [← sum_mul]
    have scaled := mul_le_mul_of_nonneg_right secondCount secondaryNonnegative
    convert scaled using 1 <;> simp only [marks, blocks, unitSecondary, tailDistributionSecondaryUnit,
      sprintTailTerminalSecondaryPrice, length] <;> ring
  have primaryEq : (∑ last ∈ coordinates, count 1 last * primary last) +
      (∑ last ∈ coordinates, ((tailDistributionMarkedFiber N last sample).card : ℝ) * primary last) / 2 =
        rate * (∑ last ∈ coordinates, tailDistributionAllCount N last sample * mass last) := by
    rw [sum_div, ← sum_add_distrib, mul_sum]
    exact sum_congr rfl (fun last _ => by unfold count primary tailDistributionAllCount; ring)
  have main := tailDistributionMainCount_le tail points unit
  have mainTotal : rate * ((∑ last ∈ coordinates, tailDistributionAllCount N last sample * mass last) +
        24 * exp ((21 / 80) * length)) ≤
      sprintTailTerminalMainPrice N (tailDistributionFiniteMass coordinates points) := by
    refine (mul_le_mul_of_nonneg_left main rateNonnegative).trans_eq ?_
    simp only [rate, tailDistributionMainRate, sprintTailTerminalMainPrice, sprintTailTerminalEffective, length] <;> ring
  rw [tailDistributionPhysicalPoint_eq_entries]
  change |tailDistributionUntested N ∅ + row 1 - (∑ mark ∈ marks, row mark) / 2| ≤ _
  calc
    _ ≤ |tailDistributionUntested N ∅| + |row 1| + |∑ mark ∈ marks, row mark| / 2 := by
      apply (abs_sub _ _).trans
      rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      exact add_le_add (abs_add_le _ _) le_rfl
    _ ≤ rate * (24 * exp ((21 / 80) * length)) +
        ((∑ last ∈ coordinates, count 1 last * primary last) + ∑ block ∈ blocks 1, secondary block) +
        ((∑ last ∈ coordinates, ((tailDistributionMarkedFiber N last sample).card : ℝ) * primary last) +
          ∑ mark ∈ marks, ∑ block ∈ blocks mark, secondary block) / 2 :=
      add_le_add (add_le_add baselineCap (rowBound 1 (Or.inl rfl)))
        (div_le_div_of_nonneg_right markedBound (by norm_num))
    _ = rate * ((∑ last ∈ coordinates, tailDistributionAllCount N last sample * mass last) +
        24 * exp ((21 / 80) * length)) +
          ((∑ block ∈ blocks 1, secondary block) +
            (∑ mark ∈ marks, ∑ block ∈ blocks mark, secondary block) / 2) := by
      rw [mul_add, ← primaryEq]
      ring
    _ ≤ _ := add_le_add mainTotal secondaryTotal

#print axioms tailDistributionPointwiseEnvelope

end
end UnifiedSievePilot
