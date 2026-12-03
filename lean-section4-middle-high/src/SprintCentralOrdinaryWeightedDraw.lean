import SprintTailDistributionFiniteAverage
import Batteries.Tactic.OpenPrivate

namespace UnifiedSievePilot

open Finset Real MeasureTheory
open scoped BigOperators

open private tail_finite_lastExp_integrable tail_finite_densityFacts
  tail_finite_chargePositive tail_finite_weightNonneg from SprintTailDistributionFiniteAverage

noncomputable section

/-- Apply the exact finite last-prime draw expectation after multiplication
by an arbitrary nonnegative deterministic price for each prime. -/
theorem centralOrdinary_weighted_finite_draw {coordinates primes : Finset ℕ}
    (physical : primes ⊆ tailLastPrimeFinite) (allPresent : primes ⊆ coordinates)
    (price : ℕ → ℝ) (nonnegative : ∀ p ∈ primes, 0 ≤ price p) :
    let sampled (points : ↥coordinates → ℝ) :=
      ∑ p ∈ primes, price p * ((tailLastPrimeHarmonicWeight p : ℝ) *
        exp (-((tailLastPrimeLabel p : ℝ) /
          (1 - (centralLastPrimeDensity p : ℝ) * sieveSample coordinates points p))))
    Integrable sampled (uniformLabelDraws coordinates) ∧
      (∫ points, sampled points ∂uniformLabelDraws coordinates) ≤
        ∑ p ∈ primes, price p * centralLastPrimeAveragedMass p := by
  intro sampled
  have integral (p : ℕ) (member : p ∈ primes) :
      Integrable (fun points : ↥coordinates → ℝ => price p * ((tailLastPrimeHarmonicWeight p : ℝ) *
        exp (-((tailLastPrimeLabel p : ℝ) /
          (1 - (centralLastPrimeDensity p : ℝ) * sieveSample coordinates points p)))))
        (uniformLabelDraws coordinates) :=
    ((tail_finite_lastExp_integrable (physical member) (allPresent member)).const_mul
      (tailLastPrimeHarmonicWeight p : ℝ)).const_mul (price p)
  refine ⟨integrable_finsetSum _ integral, ?_⟩
  unfold sampled
  rw [integral_finsetSum _ integral]
  apply sum_le_sum
  intro p member
  rw [integral_const_mul, integral_const_mul]
  obtain ⟨densityPositive, densitySmall⟩ := tail_finite_densityFacts (physical member)
  have average := centralOrdinary_actualLastTestedDraw_average (allPresent member)
    (tail_finite_chargePositive (physical member)) densityPositive densitySmall
  have mass := mul_le_mul_of_nonneg_left average (tail_finite_weightNonneg (physical member))
  apply mul_le_mul_of_nonneg_left _ (nonnegative p member)
  unfold centralLastPrimeAveragedMass
  push_cast
  simpa only [mul_div_assoc, mul_assoc] using mass

#print axioms centralOrdinary_weighted_finite_draw

end
end UnifiedSievePilot
