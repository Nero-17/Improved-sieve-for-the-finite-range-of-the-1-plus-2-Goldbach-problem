import SwitchedCoreCharacters

namespace UnifiedSievePilot

open Finset Real
open scoped Classical

noncomputable section

private theorem switched_character_fubini {α β : Type*} (triples : Finset α)
    (indices heads : Finset β) (selections : β → β → Finset β)
    (primeWeight : α → ℝ) (denominator : α → ℝ) (pairWeight : β → β → ℝ)
    (headVolume : ℝ) (packet : α → β → β → β → β → ℂ) :
    (∑ t ∈ triples, Complex.ofReal (primeWeight t) * ∑ first ∈ indices, ∑ second ∈ indices,
      Complex.ofReal (pairWeight first second / denominator t ^ 2) *
        (Complex.ofReal headVolume * ∑ head ∈ heads, ∑ selected ∈ selections first second,
          packet t first second head selected)) =
    Complex.ofReal headVolume * ∑ first ∈ indices, ∑ second ∈ indices,
      Complex.ofReal (pairWeight first second) * ∑ head ∈ heads, ∑ selected ∈ selections first second,
        ∑ t ∈ triples, Complex.ofReal (primeWeight t / denominator t ^ 2) *
          packet t first second head selected := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro first _
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro second _
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro head _
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro selected _
  apply sum_congr rfl
  intro t _
  simp only [div_eq_mul_inv, Complex.ofReal_mul]
  ring

set_option maxHeartbeats 500000 in
/-- Each physical character packet has its own weighted prime triple.
The Selberg numerator and head volume are outside that prime sum. -/
theorem switchedCoreWithWeight_eq_packetSums {N : ℕ}
    (left : 46.43 ≤ log (N : ℝ)) (right : log (N : ℝ) ≤ 46.67)
    (weight : (ℕ × ℕ × ℕ) → ℝ) :
    let length := log (N : ℝ)
    let radius := ⌊switchedRadius length⌋₊
    let eligible := switchedEligiblePrimes radius
    let indices := switchedDivisorIndices eligible radius
    let denominator := fun q : ℕ =>
      switchedDivisorMass eligible radius - switchedDivisorMass eligible (radius / q) / ((q : ℝ) - 2)
    Complex.ofReal (switchedCoreWithWeight N radius weight) =
      Complex.ofReal (ordinaryHeadVolume N) *
        ∑ first ∈ indices, ∑ second ∈ indices,
          Complex.ofReal (switchedDivisorWeight first * switchedDivisorWeight second) *
            ∑ head ∈ (switchedActiveHead N).powerset, ∑ selected ∈ (first ∩ second).powerset,
              ∑ t ∈ switchedAmbientTriples N,
                Complex.ofReal (weight t * ((1 - revisedUpperLongWeight length t.1 / 3) *
                  revisedUpperLongWeight length t.2.1 * revisedUpperLongWeight length t.2.2) /
                  4 / denominator t.1 ^ 2) *
                switchedHeadedPacketValue N radius t.1 t.2.1 t.2.2 head
                  (first ∩ second) selected ((first \ second) ∪ (second \ first)) := by
  intro length radius eligible indices denominator
  rw [switchedCoreWithWeight_eq_characterExpansion left right weight]
  exact switched_character_fubini (switchedAmbientTriples N) indices
    (switchedActiveHead N).powerset (fun first second => (first ∩ second).powerset)
    (fun t => weight t * ((1 - revisedUpperLongWeight length t.1 / 3) *
      revisedUpperLongWeight length t.2.1 * revisedUpperLongWeight length t.2.2) / 4)
    (fun t => denominator t.1)
    (fun first second => switchedDivisorWeight first * switchedDivisorWeight second)
    (ordinaryHeadVolume N)
    (fun t first second head selected => switchedHeadedPacketValue N radius t.1 t.2.1 t.2.2 head
      (first ∩ second) selected ((first \ second) ∪ (second \ first)))

#print axioms switchedCoreWithWeight_eq_packetSums

end

end UnifiedSievePilot
