import SprintCentralOrdinaryLastPrimeTail
import SprintTailTerminalLargePrimeReciprocal

namespace UnifiedSievePilot

open Finset ChenSections

noncomputable section

private theorem tailLargePrime_primeCounting_eq (p : ℕ) :
    centralOrdinaryClosedPrimeCount p = Nat.primeCounting p := by
  unfold centralOrdinaryClosedPrimeCount
  have intervals : Icc 0 p = range (p + 1) := by
    ext n
    simp only [mem_Icc, mem_range, Nat.zero_le, true_and, Nat.lt_succ_iff]
  rw [intervals]
  simp [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]

set_option maxHeartbeats 800000 in
/-- Large-last-prime reciprocal mass with the additional empty child. -/
theorem sprintTailTerminal_largePrime_harmonic_le [GeneralizedRiemannHypothesis] (primes : Finset ℕ)
    (facts : ∀ p ∈ primes, p.Prime ∧ 251 < p) :
    (∑ p ∈ primes, ((Nat.primeCounting p : ℝ) + 1) / (p : ℝ)^3) ≤ 0.000162 := by
  have base := centralLastPrime_harmonic_tail primes facts
  have extra := sprintTailTerminal_largePrime_reciprocal_le (fun p hp => (facts p hp).2)
  simp only [tailLargePrime_primeCounting_eq] at base
  simp only [add_div, sum_add_distrib]
  linarith only [base, extra]

#print axioms sprintTailTerminal_largePrime_harmonic_le

end

end UnifiedSievePilot

