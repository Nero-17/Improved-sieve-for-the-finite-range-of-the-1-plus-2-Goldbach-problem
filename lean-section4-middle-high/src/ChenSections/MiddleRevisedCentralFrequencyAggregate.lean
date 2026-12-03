import ChenSections.MiddleRevisedCentralFrequencyOuter
import ChenSections.MiddleRevisedCentralFrequencyConductorTotals
import ChenSections.MiddleRevisedCentralFrequencyWeightFactors

namespace ChenSections.MiddleRevised

open Finset Real
open scoped BigOperators

noncomputable section

/-- The R009 high-conductor scalar after the two positive sums and the last Mellin column are separated. -/
theorem commonFrequency_high_normalized_outer_bound {ι : Type*} (groups : Finset ι)
    (weight short long value : ι → ℝ)
    {R harmonic shortTop beta logWidth minimum K conductorProduct length shortMass longMass lastCap
      headMass headReciprocal : ℝ}
    (RPos : 0 < R) (harmonicNonneg : 0 ≤ harmonic) (shortTopNonneg : 0 ≤ shortTop) (betaNonneg : 0 ≤ beta)
    (logWidthNonneg : 0 ≤ logWidth) (minimumPos : 0 < minimum) (KNonneg : 0 ≤ K)
    (productPos : 0 < conductorProduct) (shortMassNonneg : 0 ≤ shortMass) (longMassNonneg : 0 ≤ longMass)
    (lastCapNonneg : 0 ≤ lastCap) (headNonneg : 0 ≤ headMass) (headBound : headMass ≤ 1)
    (weightedHeadBound : headMass * headReciprocal ≤ 17 / 225)
    (weightNonneg : ∀ group ∈ groups, 0 ≤ weight group)
    (shortNonneg : ∀ group ∈ groups, 0 ≤ short group) (longNonneg : ∀ group ∈ groups, 0 ≤ long group)
    (groupBound : ∀ group ∈ groups, value group ≤
      lastCap * sqrt (shortMass * short group) * sqrt (longMass * long group)) :
    let W := commonFrequencyTailWeight conductorProduct length
    let A := commonFrequencyConductorA R harmonic
    let B := commonFrequencyConductorB R harmonic
    let lengthTerm := commonFrequencyConductorLength R harmonic shortTop beta logWidth minimum
    (∑ group ∈ groups, weight group * long group) ≤ (2 * K * R ^ 2 * A / W) * headMass →
    (∑ group ∈ groups, weight group * short group) ≤ (R ^ 2 / W ^ 2) * (B * headMass + lengthTerm * headReciprocal) →
    conductorProduct * (∑ group ∈ groups, weight group * value group) ≤
      R ^ 2 * exp (commonFrequencyConductorTau * length) * sqrt (2 * K * A * (B + (17 / 225) * lengthTerm)) *
        (lastCap * sqrt (shortMass * longMass)) := by
  intro W A B lengthTerm longBound shortBound
  let shortTotal := ∑ group ∈ groups, weight group * short group
  let longTotal := ∑ group ∈ groups, weight group * long group
  have WPos : 0 < W := commonFrequency_tail_weight_pos productPos
  have ANonneg : 0 ≤ A := by dsimp [A, commonFrequencyConductorA]; positivity
  have BNonneg : 0 ≤ B := by dsimp [B, commonFrequencyConductorB]; positivity
  have lengthNonneg : 0 ≤ lengthTerm := by dsimp [lengthTerm, commonFrequencyConductorLength]; positivity
  have shortTotalNonneg : 0 ≤ shortTotal :=
    Finset.sum_nonneg (fun group member => mul_nonneg (weightNonneg group member) (shortNonneg group member))
  have longTotalNonneg : 0 ≤ longTotal :=
    Finset.sum_nonneg (fun group member => mul_nonneg (weightNonneg group member) (longNonneg group member))
  have longSplit : (∑ group ∈ groups, weight group * (longMass * long group)) = longMass * longTotal := by
    dsimp [longTotal]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  have shortSplit : (∑ group ∈ groups, weight group * (shortMass * short group)) = shortMass * shortTotal := by
    dsimp [shortTotal]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  have productBound : longTotal * shortTotal ≤ (2 * K * R ^ 4 * A / W ^ 3) * (B + (17 / 225) * lengthTerm) :=
    commonFrequency_high_head_product WPos KNonneg ANonneg BNonneg lengthNonneg shortTotalNonneg headNonneg
      headBound weightedHeadBound longBound shortBound
  have actual := commonFrequency_outer_cauchy groups weight (fun group => shortMass * short group)
    (fun group => longMass * long group) value lastCapNonneg weightNonneg
    (fun group member => mul_nonneg shortMassNonneg (shortNonneg group member))
    (fun group member => mul_nonneg longMassNonneg (longNonneg group member)) groupBound
  rw [shortSplit, longSplit] at actual
  have finalCauchy : (∑ group ∈ groups, weight group * value group) ≤
      (lastCap * sqrt (shortMass * longMass)) * sqrt (longTotal * shortTotal) := by
    refine actual.trans_eq ?_
    simp only [Real.sqrt_mul shortMassNonneg, Real.sqrt_mul longMassNonneg, Real.sqrt_mul longTotalNonneg]
    ring
  have combine : (∑ group ∈ groups, weight group * value group) ≤
      (lastCap * sqrt (shortMass * longMass)) * sqrt ((R ^ 4 / W ^ 3) * (2 * K * A * (B + (17 / 225) * lengthTerm))) := by
    apply finalCauchy.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply sqrt_le_sqrt
    exact productBound.trans_eq (by ring)
  calc
    _ ≤ conductorProduct * ((lastCap * sqrt (shortMass * longMass)) *
        sqrt ((R ^ 4 / W ^ 3) * (2 * K * A * (B + (17 / 225) * lengthTerm)))) :=
      mul_le_mul_of_nonneg_left combine productPos.le
    _ = (conductorProduct * sqrt ((R ^ 4 / W ^ 3) * (2 * K * A * (B + (17 / 225) * lengthTerm)))) *
        (lastCap * sqrt (shortMass * longMass)) := by ring
    _ = _ := by rw [commonFrequency_normalize_square_root productPos]

#print axioms commonFrequency_high_normalized_outer_bound

end

end ChenSections.MiddleRevised
