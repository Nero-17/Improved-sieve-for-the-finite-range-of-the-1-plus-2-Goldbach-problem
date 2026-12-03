import SprintTailSwitchedOldHead
import SprintTailSwitchedLegacyValue
import SprintTailSwitchedSmoothRetained

namespace UnifiedSievePilot

open Finset Real ChenSections.MiddleRevised
open scoped Classical

noncomputable section

private theorem sprintTailSwitched_largePrime_unit {p : ℕ} (prime : p.Prime) (large : 7 < p) :
    p.Coprime 105 := by
  have coprime (small : ℕ) (positive : 0 < small) (bound : small ≤ 7) : p.Coprime small :=
    prime.coprime_iff_not_dvd.mpr fun divides =>
      (not_le_of_gt (bound.trans_lt large)) (Nat.le_of_dvd positive divides)
  exact Nat.coprime_mul_iff_right.mpr ⟨Nat.coprime_mul_iff_right.mpr
    ⟨coprime 3 (by decide) (by decide), coprime 5 (by decide) (by decide)⟩, coprime 7 (by decide) (by decide)⟩

theorem sprintTailSwitched_legacyBlock_weighted {N radius : ℕ}
    (lower : 90 ≤ log (N : ℝ)) (NPositive : 0 < N)
    (radiusBelow : (radius : ℝ) < exp ((31 / 96) * log (N : ℝ)))
    (head : Finset ℕ) (pair : UpperSwitchSelbergPair) (admissible : pair.IsAdmissible N (radius : ℝ))
    (family : Finset (UpperSwitchSelbergCharacters head pair)) :
    let primes := (range N).filter Nat.Prime
    (∑ triple ∈ primes ×ˢ (primes ×ˢ primes), (sprintTailSwitchedSmoothWeight lower triple : ℂ) *
      upperSwitchSelbergSpectralBlock N (triple.1 * triple.2.1 * triple.2.2) head pair family) =
      ((log (N : ℝ) : ℝ) : ℂ) * upperSwitchSelbergSpectralBlockValue N head pair family
        (commonFrequencyLowPrimeValue lower pair.r) := by
  intro primes
  let triples := primes ×ˢ (primes ×ˢ primes)
  let length : ℂ := (log (N : ℝ) : ℂ)
  let factor : ℂ := upperSwitchSelbergSpectralAmplitude N head pair
  let weight := fun triple => (sprintTailSwitchedSmoothWeight lower triple : ℂ)
  let input := fun triple : ℕ × ℕ × ℕ => triple.1 * triple.2.1 * triple.2.2
  let value := fun (characters : UpperSwitchSelbergCharacters head pair) triple =>
    weight triple * upperSwitchSelbergGluedCharacter characters (input triple) *
      (if (input triple).Coprime pair.r then 1 else 0)
  let phase := upperSwitchSelbergSpectralPhase N (selected := head) (pair := pair)
  calc
    _ = ∑ triple ∈ triples, ∑ characters ∈ family, factor * phase characters * value characters triple := by
      apply sum_congr rfl
      intro triple _
      unfold upperSwitchSelbergSpectralBlock factor upperSwitchSelbergSpectralAmplitude value
      push_cast
      simp only [mul_sum]
      apply sum_congr rfl
      intro characters _
      unfold phase weight input
      push_cast
      ring
    _ = ∑ characters ∈ family, factor * phase characters * ∑ triple ∈ triples, value characters triple := by
      rw [Finset.sum_comm]
      exact sum_congr rfl (fun _ _ => (mul_sum ..).symm)
    _ = _ := by
      have primeColumns (characters : UpperSwitchSelbergCharacters head pair) :
          (∑ triple ∈ triples, value characters triple) =
            length * commonFrequencyLowPrimeValue lower pair.r (upperSwitchSelbergGluedCharacter characters) :=
        sprintTailSwitched_smoothWeight_eq_lowValue lower NPositive radiusBelow pair admissible _
      simp only [primeColumns]
      unfold upperSwitchSelbergSpectralBlockValue
      simp only [mul_sum]
      apply sum_congr rfl
      intro characters _
      change _ = length * (factor * (phase characters * _))
      ring

/-- Exact old-head representation of an actual stripped and smoothed pair.
The two full historical spectral envelopes can now be used on its terms. -/
theorem sprintTailSwitched_strippedValue_eq_legacy {N radius : ℕ}
    (lower : 90 ≤ log (N : ℝ)) (NPositive : 0 < N)
    (radiusLower : 7 ≤ radius) (radiusBelow : (radius : ℝ) < exp ((31 / 96) * log (N : ℝ)))
    (first second : Finset ℕ)
    (firstIndexed : first ∈ switchedDivisorIndices (switchedEligiblePrimes radius) radius)
    (secondIndexed : second ∈ switchedDivisorIndices (switchedEligiblePrimes radius) radius)
    (firstCoprime : ∀ p ∈ first, ¬ p ∣ N) (secondCoprime : ∀ p ∈ second, ¬ p ∣ N) :
    let primes := (range N).filter Nat.Prime
    let firstIndex := ∏ p ∈ first, p
    let secondIndex := ∏ p ∈ second, p
    (∑ triple ∈ primes ×ˢ (primes ×ˢ primes),
      (sprintTailSwitchedStrippedTerm lower radius first second triple : ℂ)) =
      ((log (N : ℝ) : ℝ) : ℂ) * ∑ head ∈ upperSwitchSelbergHeadPrimes.powerset,
        ∑ selected ∈ (first ∩ second).powerset,
          let pair : UpperSwitchSelbergPair := ⟨firstIndex, secondIndex, selected⟩
          upperSwitchSelbergSpectralBlockValue N head pair (upperSwitchSelbergCharacterFamily head pair)
            (commonFrequencyLowPrimeValue lower pair.r) := by
  intro primes firstIndex secondIndex
  let rows := upperSwitchSelbergHeadPrimes.powerset
  let columns := (first ∩ second).powerset
  let triples := primes ×ˢ (primes ×ˢ primes)
  let input := fun triple : ℕ × ℕ × ℕ => triple.1 * triple.2.1 * triple.2.2
  let weight := fun triple => (sprintTailSwitchedSmoothWeight lower triple : ℂ)
  let pair (selected : Finset ℕ) : UpperSwitchSelbergPair := ⟨firstIndex, secondIndex, selected⟩
  let block (head selected : Finset ℕ) (triple : ℕ × ℕ × ℕ) := weight triple *
    upperSwitchSelbergSpectralBlock N (input triple) head (pair selected)
      (upperSwitchSelbergCharacterFamily head (pair selected))
  have pointwise (triple : ℕ × ℕ × ℕ) (member : triple ∈ triples) :
      (sprintTailSwitchedStrippedTerm lower radius first second triple : ℂ) =
        ∑ head ∈ rows, ∑ selected ∈ columns, block head selected triple := by
    rcases triple with ⟨q,p,t⟩
    by_cases zero : sprintTailSwitchedSmoothWeight lower (q,p,t) = 0
    · simp [sprintTailSwitchedStrippedTerm, block, weight, zero]
    obtain ⟨qMember, longMembers⟩ := mem_product.mp member
    obtain ⟨pMember, tMember⟩ := mem_product.mp longMembers
    have qPrime := (mem_filter.mp qMember).2
    have pPrime := (mem_filter.mp pMember).2
    have tPrime := (mem_filter.mp tMember).2
    obtain ⟨qAbove, pAbove, tAbove, ordered, _⟩ := sprintTailSwitched_smoothWeight_support lower NPositive radiusBelow
      qPrime pPrime tPrime zero
    have unit : (q * p * t).Coprime 105 := Nat.coprime_mul_iff_left.mpr ⟨Nat.coprime_mul_iff_left.mpr
      ⟨sprintTailSwitched_largePrime_unit qPrime qAbove,
        sprintTailSwitched_largePrime_unit pPrime (radiusLower.trans_lt pAbove)⟩,
      sprintTailSwitched_largePrime_unit tPrime (radiusLower.trans_lt tAbove)⟩
    have expansion := sprintTailSwitched_strippedPair_eq_oldHead first second le_rfl ordered.le unit
      firstIndexed secondIndexed firstCoprime secondCoprime
    unfold sprintTailSwitchedStrippedTerm
    rw [Complex.ofReal_mul, expansion]
    simp only [Finset.mul_sum]
    rfl
  obtain ⟨firstFact, firstSupport⟩ := sprintTailSwitched_oldIndex (level := (radius : ℝ)) le_rfl firstIndexed firstCoprime
  obtain ⟨secondFact, secondSupport⟩ := sprintTailSwitched_oldIndex (level := (radius : ℝ)) le_rfl secondIndexed secondCoprime
  have admissible (selected : Finset ℕ) (member : selected ∈ columns) : (pair selected).IsAdmissible N (radius : ℝ) := by
    change firstIndex.primeFactors = first at firstSupport
    change secondIndex.primeFactors = second at secondSupport
    refine ⟨mem_upperSwitchSelbergIndices.mpr firstFact, mem_upperSwitchSelbergIndices.mpr secondFact, ?_⟩
    unfold UpperSwitchSelbergPair.common pair
    simp only [firstSupport, secondSupport]
    exact mem_powerset.mp member
  calc
    _ = ∑ triple ∈ triples, ∑ head ∈ rows, ∑ selected ∈ columns, block head selected triple := sum_congr rfl pointwise
    _ = _ := by
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
      apply sum_congr rfl
      intro head _
      rw [Finset.sum_comm]
      apply sum_congr rfl
      intro selected member
      exact sprintTailSwitched_legacyBlock_weighted lower NPositive radiusBelow head (pair selected) (admissible selected member) _

#print axioms sprintTailSwitched_strippedValue_eq_legacy

end

end UnifiedSievePilot
