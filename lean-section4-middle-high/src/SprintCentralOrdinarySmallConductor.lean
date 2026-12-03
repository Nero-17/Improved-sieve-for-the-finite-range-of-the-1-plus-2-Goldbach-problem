import SprintTailDistributionLastPrimeData
import OrdinaryDirectedLog

namespace UnifiedSievePilot

open Finset Real
open scoped BigOperators

noncomputable section

private def centralSmallConductorLogUpper (prime : ℕ) : ℚ :=
  (ordinaryRationalLog prime (Nat.log2 prime) 10).2

private def centralSmallConductorChildLog (last : ℕ) : ℚ :=
  ∑ p ∈ tailLastPrimeChildren last, (1 - 1 / ((p : ℚ) - 1)) * centralSmallConductorLogUpper p

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem centralSmallConductor_check :
    ∀ r : Fin 54, 11 ≤ r.val → r.val.Prime →
      0 < tailLastPrimeHarmonicWeight r.val ∧
      centralSmallConductorChildLog r.val ≤ tailLastPrimeHarmonicWeight r.val *
        (tailLastPrimeLabel r.val - 4 - centralSmallConductorLogUpper r.val) := by
  decide +kernel

private theorem centralSmallConductor_log_price {p : ℕ} (positive : 0 < p) :
    log (p : ℝ) ≤ (centralSmallConductorLogUpper p : ℝ) :=
  (ordinaryRationalLog_sound (input := p) (scale := Nat.log2 p) (Nat.log2_self_le positive.ne') 10).2

/-- For the first twelve last primes, the exact optional-child
logarithmic moment saves four units after the mandatory last test. -/
theorem centralOrdinary_smallLast_conductor {last : ℕ}
    (prime : last.Prime) (large : 11 ≤ last) (small : last ≤ 53) :
    let children := tailLastPrimeChildren last
    let mass := sprintTailTerminalChildMass children
    0 < mass ∧
      (∑ p ∈ children, (1 - ordinaryPrimeDensity p) * log (p : ℝ)) ≤
        mass * ((tailLastPrimeLabel last : ℝ) - 4 - log (last : ℝ)) := by
  intro children mass
  have certified := centralSmallConductor_check ⟨last, by omega⟩ large prime
  have weightPositive : (0 : ℝ) < tailLastPrimeHarmonicWeight last := Rat.cast_pos.mpr certified.1
  have directed := (Rat.cast_le (K := ℝ)).mpr certified.2
  push_cast at directed
  have column : (∑ p ∈ children, (1 - ordinaryPrimeDensity p) * log (p : ℝ)) ≤
      (centralSmallConductorChildLog last : ℝ) := by
    unfold centralSmallConductorChildLog
    push_cast
    apply sum_le_sum
    intro p member
    have pLarge : (11 : ℝ) ≤ p := by exact_mod_cast (mem_filter.mp member).2.1
    have pPrime := (mem_filter.mp member).2.2
    unfold ordinaryPrimeDensity
    exact mul_le_mul_of_nonneg_left (centralSmallConductor_log_price pPrime.pos)
      (sub_nonneg.mpr ((div_le_one (by linarith only [pLarge])).mpr (by linarith only [pLarge])))
  have endOrder : (tailLastPrimeLabel last : ℝ) - 4 - (centralSmallConductorLogUpper last : ℝ) ≤
      (tailLastPrimeLabel last : ℝ) - 4 - log (last : ℝ) :=
    sub_le_sub_left (centralSmallConductor_log_price prime.pos) _
  have massEq : (tailLastPrimeHarmonicWeight last : ℝ) = mass := tail_lastPrimeHarmonicWeight_real prime large
  refine ⟨massEq ▸ weightPositive, ?_⟩
  rw [← massEq]
  exact column.trans (directed.trans (mul_le_mul_of_nonneg_left endOrder weightPositive.le))

#print axioms centralOrdinary_smallLast_conductor

end
end UnifiedSievePilot
