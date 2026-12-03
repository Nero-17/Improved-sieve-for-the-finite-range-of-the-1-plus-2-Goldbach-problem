import SwitchedVirtualMoments
import SwitchedPhysical

namespace UnifiedSievePilot

open Finset
open scoped Classical

noncomputable section

def switchedPairProduct (N input radius : ℕ) (first second : Finset ℕ) : ℝ :=
  ∏ p ∈ first ∪ second,
    if p ∈ switchedMissingPrimes N radius then
      switchedCenteredMoment p (switchedPairedExponent first second p)
    else switchedCenteredFactor N input p ^ switchedPairedExponent first second p

theorem switchedVirtualPair_eq_localMoments (N input radius : ℕ) (first second : Finset ℕ) :
    switchedVirtualAverage (switchedMissingPrimes N radius).toList
      (fun hits => (∏ p ∈ first, switchedVirtualCenteredFactor N input radius hits p) *
        (∏ p ∈ second, switchedVirtualCenteredFactor N input radius hits p)) ∅ =
      switchedPairProduct N input radius first second := by
  simp_rw [switchedCenteredProduct_pair]
  have coordinate (hits : Finset ℕ) (p : ℕ) :
      switchedVirtualCenteredFactor N input radius hits p =
        if p ∈ (switchedMissingPrimes N radius).toList then switchedCenteredCoordinate hits p
        else switchedCenteredFactor N input p := by
    simp [switchedVirtualCenteredFactor, switchedCenteredCoordinate]
  simp_rw [coordinate]
  rw [switchedVirtualAverage_mixedProduct _ (Finset.nodup_toList _) _ _ _]
  simp [switchedPairProduct]

/-- An exact double sum of independent local moments for the actual
compensated square, including the short-prime denominator and normalization. -/
theorem switchedPhysicalSquare_eq_pairSum (N radius short firstLong secondLong : ℕ) :
    let primes := switchedEligiblePrimes radius
    let indices := switchedDivisorIndices primes radius
    let input := short * firstLong * secondLong
    let denominator := switchedDivisorMass primes radius -
      switchedDivisorMass primes (radius / short) / ((short : ℝ) - 2)
    switchedPhysicalSquare N radius short firstLong secondLong =
      (∑ first ∈ indices, ∑ second ∈ indices,
        (switchedDivisorWeight first * switchedDivisorWeight second / denominator ^ 2) *
          switchedPairProduct N input radius first second) /
        switchedVirtualSurvivalProduct (switchedMissingPrimes N radius).toList := by
  intro primes indices input denominator
  let term (hits first : Finset ℕ) := switchedDivisorWeight first *
    ∏ p ∈ first, switchedVirtualCenteredFactor N input radius hits p
  have expansion (hits : Finset ℕ) :
      ((∑ first ∈ indices, term hits first) / denominator) ^ 2 =
        ∑ first ∈ indices, ∑ second ∈ indices,
          (switchedDivisorWeight first * switchedDivisorWeight second / denominator ^ 2) *
            ((∏ p ∈ first, switchedVirtualCenteredFactor N input radius hits p) *
              (∏ p ∈ second, switchedVirtualCenteredFactor N input radius hits p)) := by
    rw [div_pow, pow_two (∑ first ∈ indices, term hits first), Finset.sum_mul]
    simp_rw [Finset.mul_sum, Finset.sum_div]
    apply sum_congr rfl
    intro first _
    apply sum_congr rfl
    intro second _
    dsimp only [term, div_eq_mul_inv]
    ring
  unfold switchedPhysicalSquare
  change (switchedVirtualAverage _ (fun hits => ((∑ first ∈ indices, term hits first) / denominator) ^ 2)
      ∅ / _) = _
  simp_rw [expansion, switchedVirtualAverage_finsetSum, switchedVirtualAverage_mul_constant,
    switchedVirtualPair_eq_localMoments]

theorem switchedPairProduct_zero_of_missing_asymmetric {N input radius prime : ℕ}
    {first second : Finset ℕ} (missing : prime ∈ switchedMissingPrimes N radius)
    (onlyOne : (prime ∈ first ∧ prime ∉ second) ∨ (prime ∈ second ∧ prime ∉ first)) :
    switchedPairProduct N input radius first second = 0 := by
  have large : 2 < prime := (by decide : 2 < 11).trans_le
    (switchedEligiblePrimes_spec (mem_filter.mp missing).1).1
  have member : prime ∈ first ∪ second :=
    mem_union.mpr (onlyOne.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1))
  have exponentOne : switchedPairedExponent first second prime = 1 := by
    rcases onlyOne with ⟨firstOnly, secondAbsent⟩ | ⟨secondOnly, firstAbsent⟩
    · simp [switchedPairedExponent, firstOnly, secondAbsent]
    · simp [switchedPairedExponent, secondOnly, firstAbsent]
  unfold switchedPairProduct
  exact prod_eq_zero member (by simp [missing, exponentOne, switchedCenteredMoment_one large])

#print axioms switchedVirtualPair_eq_localMoments
#print axioms switchedPhysicalSquare_eq_pairSum
#print axioms switchedPairProduct_zero_of_missing_asymmetric

end

end UnifiedSievePilot
