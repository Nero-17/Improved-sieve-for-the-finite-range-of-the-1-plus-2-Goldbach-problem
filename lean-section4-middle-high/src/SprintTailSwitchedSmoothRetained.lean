import SprintTailSwitchedSmoothExpansion
import SprintTailSwitchedPairTransport

namespace UnifiedSievePilot

open Finset Real
open scoped Classical

noncomputable section

def sprintTailSwitchedStrippedTerm {N : ℕ} (lower : 90 ≤ log (N : ℝ)) (radius : ℕ)
    (first second : Finset ℕ) (triple : ℕ × ℕ × ℕ) : ℝ :=
  let input := triple.1 * triple.2.1 * triple.2.2
  sprintTailSwitchedSmoothWeight lower triple *
    (switchedHeadIndicator N (N - input) *
      (switchedDivisorWeight first * switchedDivisorWeight second *
        switchedPairProduct N input radius first second))

/-- The smooth positive square expressed as retained physical pairs, before
choosing the historical head expansion. -/
theorem sprintTailSwitched_smoothCore_eq_retained {N radius : ℕ}
    (lower : 90 ≤ log (N : ℝ)) (NPositive : 0 < N)
    (radiusLower : 7 ≤ radius) (radiusBelow : (radius : ℝ) < exp ((31 / 96) * log (N : ℝ))) :
    let primes := (range N).filter Nat.Prime
    let missing := switchedMissingPrimes N radius
    let mass := switchedDivisorMass (switchedEligiblePrimes radius) radius
    sprintTailSwitchedSmoothCore lower radius =
      (∑ pair ∈ sprintTailSwitchedRetainedPairs N radius,
        switchedDivisorWeight (pair.1 ∩ missing) * ∑ triple ∈ primes ×ˢ (primes ×ˢ primes),
          sprintTailSwitchedStrippedTerm lower radius (pair.1 \ missing) (pair.2 \ missing) triple) / mass ^ 2 := by
  intro primes missing mass
  let triples := primes ×ˢ (primes ×ˢ primes)
  let indices := switchedDivisorIndices (switchedEligiblePrimes radius) radius
  let retained := sprintTailSwitchedRetainedPairs N radius
  let virtual := switchedVirtualSurvivalProduct missing.toList
  let weight := sprintTailSwitchedSmoothWeight lower
  let smooth := sprintTailSwitchedSmoothTerm lower radius
  let term (pair : Finset ℕ × Finset ℕ) (triple : ℕ × ℕ × ℕ) :=
    switchedDivisorWeight (pair.1 ∩ missing) *
      sprintTailSwitchedStrippedTerm lower radius (pair.1 \ missing) (pair.2 \ missing) triple
  have pointwise (triple : ℕ × ℕ × ℕ) (member : triple ∈ triples) :
      virtual * smooth triple = (∑ pair ∈ retained, term pair triple) / mass ^ 2 := by
    rcases triple with ⟨q,p,t⟩
    let input := q * p * t
    let head := switchedHeadIndicator N (N - input)
    have form : virtual * smooth (q,p,t) =
        (weight (q,p,t) * head) * (virtual * sprintTailSwitchedUniformSquare N radius q p t) := by
      unfold smooth sprintTailSwitchedSmoothTerm weight sprintTailSwitchedSmoothWeight head input
      dsimp only [Prod.fst, Prod.snd]
      ring
    rw [form]
    by_cases zero : weight (q,p,t) = 0
    · simp [zero, term, sprintTailSwitchedStrippedTerm,
        ← show weight = sprintTailSwitchedSmoothWeight lower from rfl]
    obtain ⟨qMember, longMembers⟩ := mem_product.mp member
    obtain ⟨pMember, tMember⟩ := mem_product.mp longMembers
    have qPrime := (mem_filter.mp qMember).2
    have shortAbove := (sprintTailSwitched_smoothWeight_support lower NPositive radiusBelow qPrime
      (mem_filter.mp pMember).2 (mem_filter.mp tMember).2 zero).1
    have denominatorNonzero : sprintTailSwitchedDenominator radius q ≠ 0 :=
      (switchedCompensator_denominator_pos (fun _ included => (by decide : 2 < 11).trans_le
        (switchedEligiblePrimes_spec included).1) ((by decide : 0 < 7).trans_le radiusLower)
        ((by decide : 3 < 7).trans shortAbove)).ne'
    rw [sprintTailSwitched_uniformSquare_eq_pairSum N radius q p t denominatorNonzero]
    have stripped :
        (∑ first ∈ indices, ∑ second ∈ indices,
          switchedDivisorWeight first * switchedDivisorWeight second *
            switchedPairProduct N input radius first second) =
          ∑ pair ∈ retained, switchedDivisorWeight (pair.1 ∩ missing) *
            (switchedDivisorWeight (pair.1 \ missing) * switchedDivisorWeight (pair.2 \ missing) *
              switchedPairProduct N input radius (pair.1 \ missing) (pair.2 \ missing)) := by
      unfold retained sprintTailSwitchedRetainedPairs
      rw [sum_filter, sum_product]
      apply sum_congr rfl
      intro first _
      apply sum_congr rfl
      intro second _
      exact sprintTailSwitched_physical_pair_strip N input radius first second
    change (weight (q,p,t) * head) * ((∑ first ∈ indices, ∑ second ∈ indices,
      switchedDivisorWeight first * switchedDivisorWeight second *
        switchedPairProduct N input radius first second) / mass ^ 2) = _
    rw [stripped, ← mul_div_assoc, mul_sum]
    congr 1
    apply sum_congr rfl
    intro pair _
    unfold term sprintTailSwitchedStrippedTerm weight head input
    dsimp only [Prod.fst, Prod.snd]
    ring
  change virtual * (∑ triple ∈ triples, smooth triple) = _
  rw [mul_sum]
  calc
    _ = ∑ triple ∈ triples, (∑ pair ∈ retained, term pair triple) / mass ^ 2 :=
      sum_congr rfl pointwise
    _ = _ := by
      rw [← sum_div, Finset.sum_comm]
      simp only [term, ← mul_sum, retained, triples]

#print axioms sprintTailSwitched_smoothCore_eq_retained

end

end UnifiedSievePilot
