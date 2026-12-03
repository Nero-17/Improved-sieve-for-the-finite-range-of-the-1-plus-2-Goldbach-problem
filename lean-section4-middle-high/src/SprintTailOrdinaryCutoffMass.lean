import SprintTailOrdinaryUncutMass
import SprintTailOrdinaryWheel

namespace UnifiedSievePilot

open Real Finset
open scoped Classical

noncomputable section

/-- Harmonic weight removed by the physical cutoff on Selberg factors. -/
def sprintTailOrdinaryOmittedSquareMass (radius ceiling : ℝ) : ℝ :=
  ∑ index ∈ sprintChordSquareSupport radius radius \ sprintChordSquareSupport radius ceiling,
    1 / sprintChordSquareFactor index

/-- The explicit uncut mass, minus the ordinary cutoff charge and the
Selberg square's uniform subtraction on the wheel. -/
theorem sprintTailOrdinaryNormalizer_lower_of_omitted {radius ceiling : ℝ}
    (radiusLarge : 1000000 ≤ radius) (radiusLog : 19.5 ≤ log radius) :
    0.28395 * log radius + (0.625 - 0.266675) - sprintTailOrdinaryOmittedSquareMass radius ceiling ≤
      sprintChordSquareNormalizer radius ceiling := by
  let retained := sprintChordSquareSupport radius ceiling
  let uncut := sprintChordSquareSupport radius radius
  have radiusPositive : 0 < radius := by linarith only [radiusLarge]
  have subset : retained ⊆ uncut := by
    intro index member
    obtain ⟨inRange, squarefree, coprime, _⟩ := mem_filter.mp member
    have upper : (index : ℝ) ≤ radius := (Nat.le_floor_iff radiusPositive.le).mp
      (Nat.lt_succ_iff.mp (mem_range.mp inRange))
    refine mem_filter.mpr ⟨inRange, squarefree, coprime, ?_⟩
    intro p factor
    have pBound : p ≤ index := Nat.le_of_dvd
      (Nat.pos_of_ne_zero squarefree.ne_zero) (Nat.dvd_of_mem_primeFactors factor)
    exact (Nat.cast_le.mpr pBound).trans upper
  have wheelSubset : retained ⊆ sprintTailWheelThirty radius := by
    intro index member
    exact mem_filter.mpr ⟨(mem_filter.mp member).1, (mem_filter.mp member).2.2.1⟩
  have wheelCard := sprintTailWheelThirty_card radiusPositive.le
  have retainedCard : (retained.card : ℝ) ≤ (4 / 15) * radius + 8 :=
    (Nat.cast_le.mpr (card_le_card wheelSubset)).trans wheelCard
  have subtractBound : (retained.card : ℝ) / radius ≤ 0.266675 := by
    apply (div_le_iff₀ radiusPositive).mpr
    linarith only [radiusLarge, retainedCard]
  have removed : (∑ index ∈ retained, 1 / sprintChordSquareFactor index) +
      sprintTailOrdinaryOmittedSquareMass radius ceiling =
        ∑ index ∈ uncut, 1 / sprintChordSquareFactor index := by
    unfold sprintTailOrdinaryOmittedSquareMass
    rw [add_comm]
    exact sum_sdiff subset
  have exact : sprintChordSquareNormalizer radius ceiling = (∑ index ∈ retained,
      1 / sprintChordSquareFactor index) - (retained.card : ℝ) / radius := by
    unfold sprintChordSquareNormalizer sprintChordSquareCoefficient
    change (∑ index ∈ retained, (1 / sprintChordSquareFactor index - 1 / radius)) = _
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
    ring
  have raw := sprintTailOrdinaryUncutMass_lower radiusPositive radiusLog
  change _ ≤ ∑ index ∈ uncut, 1 / sprintChordSquareFactor index at raw
  rw [exact]
  linarith only [raw, removed, subtractBound]

#print axioms sprintTailOrdinaryNormalizer_lower_of_omitted

end

end UnifiedSievePilot
