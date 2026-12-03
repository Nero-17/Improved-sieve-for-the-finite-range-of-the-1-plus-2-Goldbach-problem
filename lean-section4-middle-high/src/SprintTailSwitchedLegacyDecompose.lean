import SprintTailSwitchedLegacyTransport

namespace UnifiedSievePilot

open Finset Real ChenSections.MiddleRevised
open scoped Classical

noncomputable section

def sprintTailSwitchedLegacyPrincipalPart {N : ℕ} (lower : 90 ≤ log (N : ℝ)) (radius : ℕ) : ℂ :=
  sprintTailSwitchedLegacyPart lower radius upperSwitchSelbergPrincipalCharacters

/-- The actual smoothed core is the historical principal part plus the
historical nonprincipal part, restricted to the genuine retained pairs. -/
theorem sprintTailSwitched_smoothCore_eq_legacyParts {N radius : ℕ}
    (lower : 90 ≤ log (N : ℝ)) (NPositive : 0 < N)
    (radiusLower : 7 ≤ radius) (radiusBelow : (radius : ℝ) < exp ((31 / 96) * log (N : ℝ))) :
    Complex.ofReal (sprintTailSwitchedSmoothCore lower radius) =
      sprintTailSwitchedLegacyPrincipalPart lower radius + sprintTailSwitchedLegacySpectralPart lower radius := by
  let retained := sprintTailSwitchedRetainedPairs N radius
  let missing := switchedMissingPrimes N radius
  let mass := switchedDivisorMass (switchedEligiblePrimes radius) radius
  let primes := (range N).filter Nat.Prime
  let triples := primes ×ˢ (primes ×ˢ primes)
  have full : Complex.ofReal (sprintTailSwitchedSmoothCore lower radius) =
      sprintTailSwitchedLegacyPart lower radius upperSwitchSelbergCharacterFamily := by
    rw [sprintTailSwitched_smoothCore_eq_retained lower NPositive radiusLower radiusBelow]
    unfold sprintTailSwitchedLegacyPart
    simp only [Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow, Finset.sum_div]
    conv_rhs => rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro original member
    obtain ⟨left, right⟩ := mem_product.mp (mem_filter.mp member).1
    obtain ⟨leftIndexed, leftCoprime⟩ := sprintTailSwitched_strippedIndex (N := N) left
    obtain ⟨rightIndexed, rightCoprime⟩ := sprintTailSwitched_strippedIndex (N := N) right
    have expanded := sprintTailSwitched_strippedValue_eq_legacy lower NPositive radiusLower radiusBelow _ _
      leftIndexed rightIndexed leftCoprime rightCoprime
    have leftFactors := (sprintTailSwitched_oldIndex (level := (radius : ℝ)) le_rfl leftIndexed leftCoprime).2
    have rightFactors := (sprintTailSwitched_oldIndex (level := (radius : ℝ)) le_rfl rightIndexed rightCoprime).2
    rw [leftFactors, rightFactors, expanded]
    ring
  rw [full]
  have split (head : Finset ℕ) (pair : UpperSwitchSelbergPair) :
      upperSwitchSelbergSpectralBlockValue N head pair (upperSwitchSelbergCharacterFamily head pair)
        (commonFrequencyLowPrimeValue lower pair.r) =
        upperSwitchSelbergSpectralBlockValue N head pair (upperSwitchSelbergPrincipalCharacters head pair)
          (commonFrequencyLowPrimeValue lower pair.r) +
        upperSwitchSelbergSpectralBlockValue N head pair (upperSwitchSelbergNonprincipalCharacters head pair)
          (commonFrequencyLowPrimeValue lower pair.r) := by
    unfold upperSwitchSelbergSpectralBlockValue upperSwitchSelbergPrincipalCharacters upperSwitchSelbergNonprincipalCharacters
    rw [← mul_add, sum_filter_add_sum_filter_not]
  unfold sprintTailSwitchedLegacyPrincipalPart sprintTailSwitchedLegacySpectralPart sprintTailSwitchedLegacyPart
  simp only [split, sum_add_distrib, mul_add]

#print axioms sprintTailSwitched_smoothCore_eq_legacyParts

end

end UnifiedSievePilot
