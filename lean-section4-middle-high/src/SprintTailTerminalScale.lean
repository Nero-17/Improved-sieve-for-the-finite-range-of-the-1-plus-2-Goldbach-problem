import SprintTailOrdinaryVolumeSharp
import SprintTailBaseVolumeTransfer

namespace UnifiedSievePilot

open Finset Real ChenSections

noncomputable section

/-- Physical sieve scale with the quantity used in the late distribution
normalization, after removal of prime divisors of the even number. -/
theorem sprintTailTerminal_scale_lower [GeneralizedRiemannHypothesis] {N : ℕ}
    (tail : 280 ≤ log (N : ℝ)) :
    ((N : ℝ) / 6) * (0.7397 / ((3 / 32) * log (N : ℝ))) ≤ sieveScale N := by
  let cutoff := exp ((3 / 32) * log (N : ℝ))
  have numberPositive : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at tail)
  have lengthPositive : 0 < log (N : ℝ) := by linarith only [tail]
  have setEq : (Icc 3 ⌊cutoff⌋₊).filter Nat.Prime =
      (range (⌊cutoff⌋₊ + 1)).filter (fun p : ℕ => 2 < p ∧ p.Prime) := by
    ext p
    simp only [mem_filter, mem_Icc, mem_range, Nat.lt_succ_iff]
    constructor
    · rintro ⟨⟨large, below⟩, prime⟩
      exact ⟨below, by omega, prime⟩
    · rintro ⟨below, large, prime⟩
      exact ⟨⟨by omega, below⟩, prime⟩
  have closedEq :
      (∏ p ∈ (Icc 3 ⌊cutoff⌋₊).filter Nat.Prime, (1 - 1 / ((p : ℝ) - 1))) =
        ordinaryPrimeVolumeBefore cutoff := by
    rw [sprintTailOrdinaryPrimeVolume_eq_allOdd numberPositive, setEq] <;> rfl
  apply sprintTailBase_volume_from_closedProduct lengthPositive
  change (0.7397 : ℝ) ≤ (3 / 32) * log (N : ℝ) *
    (∏ p ∈ (Icc 3 ⌊cutoff⌋₊).filter Nat.Prime, (1 - 1 / ((p : ℝ) - 1)))
  have denominatorPositive : 0 < (3 / 32 : ℝ) * log (N : ℝ) := by positivity
  rw [closedEq, mul_comm]
  apply (div_le_iff₀ denominatorPositive).mp
  exact (div_le_div_of_nonneg_right (by norm_num : (0.7397 : ℝ) ≤ 0.740) denominatorPositive.le).trans
    (sprintTailOrdinaryPrimeVolume_sharp tail)

#print axioms sprintTailTerminal_scale_lower

end

end UnifiedSievePilot
