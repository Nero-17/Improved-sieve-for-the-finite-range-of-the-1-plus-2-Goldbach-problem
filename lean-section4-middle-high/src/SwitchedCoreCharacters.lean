import SwitchedCoreExpansion
import SwitchedHeadedExpansion
import SwitchedShortBands

namespace UnifiedSievePilot

open Finset Real
open scoped Classical

noncomputable section

set_option maxHeartbeats 420000 in
/-- The full switched core is an exact sum of physical primitive-character
terms, with the actual head volume and moving Selberg denominator. -/
theorem switchedCoreWithWeight_eq_characterExpansion {N : ℕ}
    (left : 46.43 ≤ log (N : ℝ)) (right : log (N : ℝ) ≤ 46.67) (weight : (ℕ × ℕ × ℕ) → ℝ) :
    let length := log (N : ℝ)
    let radius := ⌊switchedRadius length⌋₊
    let eligible := switchedEligiblePrimes radius
    let indices := switchedDivisorIndices eligible radius
    let denominator := fun q : ℕ =>
      switchedDivisorMass eligible radius - switchedDivisorMass eligible (radius / q) / ((q : ℝ) - 2)
    Complex.ofReal (switchedCoreWithWeight N radius weight) =
      ∑ t ∈ switchedAmbientTriples N,
        Complex.ofReal (weight t * ((1 - revisedUpperLongWeight length t.1 / 3) *
          revisedUpperLongWeight length t.2.1 * revisedUpperLongWeight length t.2.2) / 4) *
          ∑ first ∈ indices, ∑ second ∈ indices,
            Complex.ofReal (switchedDivisorWeight first * switchedDivisorWeight second / denominator t.1 ^ 2) *
            ((ordinaryHeadVolume N : ℂ) *
              ∑ head ∈ (switchedActiveHead N).powerset, ∑ selected ∈ (first ∩ second).powerset,
                switchedHeadedPacketValue N radius t.1 t.2.1 t.2.2 head
                  (first ∩ second) selected ((first \ second) ∪ (second \ first))) := by
  intro length radius eligible indices denominator
  have positive : 0 < length := by
    change 0 < log (N : ℝ)
    linarith only [left]
  have geometry := switched_pilot_geometry left right
  have radiusLower : 7 ≤ radius := (Nat.le_floor_iff (switchedRadius_pos length).le).mpr
    ((by norm_num : (7 : ℝ) ≤ 689).trans geometry.1.le)
  rw [switchedCoreWithWeight_eq_pairExpansion N radius weight, Complex.ofReal_sum]
  apply sum_congr rfl
  intro t member
  obtain ⟨q, r, s⟩ := t
  dsimp only [Prod.fst, Prod.snd]
  let input := q * r * s
  let headWeight := switchedHeadIndicator N (N - input)
  let outer := weight (q, r, s) * ((1 - revisedUpperLongWeight length q / 3) *
    revisedUpperLongWeight length r * revisedUpperLongWeight length s) / 4
  by_cases firstZero : revisedUpperLongWeight length r = 0
  · have zero : revisedUpperLongWeight (log (N : ℝ)) r = 0 := firstZero
    simp only [length, zero, mul_zero, zero_mul, zero_div, Complex.ofReal_zero]
  by_cases secondZero : revisedUpperLongWeight length s = 0
  · have zero : revisedUpperLongWeight (log (N : ℝ)) s = 0 := secondZero
    simp only [length, zero, mul_zero, zero_mul, zero_div, Complex.ofReal_zero]
  obtain ⟨primeProduct, inputBelow, qAboveCut, _, _⟩ := mem_filter.mp member
  obtain ⟨qMember, other⟩ := mem_product.mp primeProduct
  obtain ⟨rMember, sMember⟩ := mem_product.mp other
  have qPrime := (mem_filter.mp qMember).2
  have rPrime := (mem_filter.mp rMember).2
  have sPrime := (mem_filter.mp sMember).2
  have cutoffLower : (77 : ℝ) < exp ((3 / 32 : ℝ) * length) := by
    convert geometry.2.2.1 using 2 <;> ring
  have qAbove : 7 < q := by
    have realAbove := cutoffLower.trans qAboveCut
    have naturalAbove : 77 < q := by exact_mod_cast realAbove
    omega
  have longPrimeAbove (p : ℕ) (prime : p.Prime) (nonzero : revisedUpperLongWeight length p ≠ 0) :
      radius < p := by
    have longGate : exp ((31 / 96 : ℝ) * length) < (p : ℝ) := by
      by_contra! notAbove
      exact nonzero (revisedUpperLongWeight_eq_zero positive prime.pos notAbove)
    have aboveRadius : switchedRadius length < exp ((31 / 96 : ℝ) * length) := by
      convert switchedRadius_lt_longGate positive using 2 <;> ring
    have realAbove : (radius : ℝ) < p :=
      (Nat.floor_le (switchedRadius_pos length).le).trans_lt (aboveRadius.trans longGate)
    exact_mod_cast realAbove
  have splitOuter :
      weight (q, r, s) * ((1 - revisedUpperLongWeight length q / 3) * revisedUpperLongWeight length r *
        revisedUpperLongWeight length s * headWeight) / 4 = outer * headWeight := by
    unfold outer
    ring
  have castExpansion :
      Complex.ofReal ((outer * headWeight) *
        ∑ first ∈ indices, ∑ second ∈ indices,
          (switchedDivisorWeight first * switchedDivisorWeight second / denominator q ^ 2) *
            switchedPairProduct N input radius first second) =
        Complex.ofReal outer *
          ∑ first ∈ indices, ∑ second ∈ indices,
            Complex.ofReal (switchedDivisorWeight first * switchedDivisorWeight second / denominator q ^ 2) *
              Complex.ofReal (headWeight * switchedPairProduct N input radius first second) := by
    have operation (outer head : ℝ) (inside : ℝ) : (outer * head) * inside = outer * (head * inside) := by ring
    rw [operation, Complex.ofReal_mul]
    congr 1
    simp only [Finset.mul_sum, Complex.ofReal_sum]
    apply sum_congr rfl
    intro first _
    apply sum_congr rfl
    intro second _
    simp only [Complex.ofReal_mul]
    ring
  change Complex.ofReal ((weight (q, r, s) * ((1 - revisedUpperLongWeight length q / 3) *
    revisedUpperLongWeight length r * revisedUpperLongWeight length s * headWeight) / 4) *
      (∑ first ∈ indices, ∑ second ∈ indices,
        (switchedDivisorWeight first * switchedDivisorWeight second / denominator q ^ 2) *
          switchedPairProduct N input radius first second)) = _
  rw [splitOuter, castExpansion]
  congr 1
  apply sum_congr rfl
  intro first firstIn
  apply sum_congr rfl
  intro second secondIn
  congr 1
  have pairEligible : first ∪ second ⊆ eligible := fun p inside =>
    (mem_union.mp inside).elim ((mem_powerset.mp (mem_filter.mp firstIn).1) ·)
      ((mem_powerset.mp (mem_filter.mp secondIn).1) ·)
  exact switchedHeadTimesPair_eq_headedExpansion qPrime qAbove rPrime sPrime radiusLower
    (longPrimeAbove r rPrime firstZero) (longPrimeAbove s sPrime secondZero) inputBelow.le first second pairEligible

#print axioms switchedCoreWithWeight_eq_characterExpansion

end

end UnifiedSievePilot
