import SprintTailOrdinarySquareGeometry
import SprintCentralOrdinarySquareAbsorption
import SprintCentralOrdinarySquareRadius
import SprintCentralOrdinaryVirtualPrice
import SprintChordNormalized

namespace UnifiedSievePilot

open Real Finset ChenSections
open scoped Classical

noncomputable section

/-- The actual high mark has the full squarefree Selberg price, with
the lost prime-power chains restored explicitly. -/
theorem sprintCentralOrdinaryMarkedColumn_le_squarePrice [GeneralizedRiemannHypothesis] {N mark : ℕ}
    (lengthLower : 90 ≤ log (N : ℝ)) (markMember : mark ∈ ordinaryPrunedHighMarkIndices N)
    (markActive : ¬mark ∣ N) (bases : Finset ℕ) (basesPrime : ∀ p ∈ bases, p.Prime)
    (basesBound : bases.card ≤ 512)
    (wheel : let length := log (N : ℝ)
      let radius := ordinaryMarkedSquareRadius length mark
      let support := sprintChordSquareSupport radius (exp ((3 / 32) * length))
      (∑ m ∈ support, sprintChordSquareCoefficient radius m * sprintChordSquareFactor m) / radius ≤ 0.150175) :
    let length := log (N : ℝ)
    let radius := ordinaryMarkedSquareRadius length mark
    let ceiling := exp ((3 / 32) * length)
    let support := sprintChordSquareSupport radius ceiling
    let mass := ∑ m ∈ support, sprintChordSquareCoefficient radius m * sprintChordSquareFactor m
    ordinaryPrunedSievedColumn N mark bases ≤
      sieveScale N * ((3 / 8 : ℝ) / ordinaryPrimeVolumeBefore ceiling) * (1 / ((mark : ℝ) - 1)) *
        (1 / sprintChordSquareNormalizer radius ceiling -
          0.004 * ((mass / radius) / sprintChordSquareNormalizer radius ceiling ^ 2)) + (radius + 1) * (length / 4) := by
  intro length radius ceiling support mass
  have lengthPositive : 0 < length := by dsimp [length]; linarith only [lengthLower]
  have number : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at lengthLower)
  have markHigh := lt_of_not_ge (mem_filter.mp markMember).2
  have markInfo := (mem_filter.mp (mem_filter.mp markMember).1).2
  have markPrime := markInfo.1
  have geometry := sprintCentralOrdinarySquareRadius_geometry lengthLower markHigh.le markInfo.2.2
  rw [← sprintTailOrdinarySquareRadius_eq lengthPositive markPrime.pos] at geometry
  have radiusLarge : 1 < radius := (by norm_num : (1 : ℝ) < 200).trans geometry.1
  have radiusFive : 5 ≤ radius := (show (5 : ℝ) ≤ 200 by norm_num).trans geometry.1.le
  have radiusPositive := zero_lt_one.trans radiusLarge
  have headValid : (5 : ℝ) ≤ ceiling := by
    dsimp [ceiling]
    linarith only [lengthLower, add_one_le_exp ((3 / 32) * length)]
  let extra := sprintTailOrdinarySquarePruning radius
  let enlarged := bases ∪ extra
  have extraPrime (p : ℕ) (member : p ∈ extra) : p.Prime := (mem_filter.mp member).2
  have enlargedPrime (p : ℕ) (member : p ∈ enlarged) : p.Prime :=
    (mem_union.mp member).elim (basesPrime p) (extraPrime p)
  have enlargedSupport (p : ℕ) (prime : p.Prime) (below : (p : ℝ) ≤ radius) : p ∈ enlarged :=
    mem_union_right _ (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_iff.mpr (Nat.le_floor below)), prime⟩)
  have extraBound := sprintTailOrdinarySquarePruning_card radiusPositive.le
  have enlargedBound : (enlarged.card : ℝ) ≤ exp (0.119 * length) + 515 := by
    have cardBound : (enlarged.card : ℝ) ≤ (bases.card : ℝ) + (extra.card : ℝ) := by
      exact_mod_cast card_union_le bases extra
    have original : (bases.card : ℝ) ≤ 512 := by exact_mod_cast basesBound
    change (extra.card : ℝ) ≤ radius + 1 at extraBound
    linarith only [cardBound, original, extraBound, geometry.2.1]
  have secondary := sprintCentralOrdinarySquare_secondary lengthLower enlarged enlargedBound
  have absorption := sprintCentralOrdinarySquare_absorption lengthLower markPrime.pos wheel
  have projected := sprintCentralPrunedVirtualColumn_retained_GRH lengthLower markPrime markActive markHigh enlarged
    enlargedPrime secondary enlargedSupport headValid radiusFive radiusLarge 0.004 absorption
  have physical := sprintChordNormalizedColumn_le number markPrime.one_lt enlarged headValid radiusLarge projected
  have restoration := sprintTailOrdinaryMarkedColumn_pruning (q := mark) number bases extra extraPrime
  exact restoration.trans (add_le_add physical
    (mul_le_mul_of_nonneg_right extraBound (by positivity : 0 ≤ length / 4)))

#print axioms sprintCentralOrdinaryMarkedColumn_le_squarePrice

end

end UnifiedSievePilot
