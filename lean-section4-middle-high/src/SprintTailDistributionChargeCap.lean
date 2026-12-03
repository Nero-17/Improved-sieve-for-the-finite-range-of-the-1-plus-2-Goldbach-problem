import SprintTailDistributionLastPrimeData
import SprintCentralOrdinaryLastPrimeMass

namespace UnifiedSievePilot

open Finset Real

private theorem tail_finiteLastCharge_checked :
    ∀ p : ↥tailLastPrimeFinite, 0 < tailLastPrimeLabel p.val ∧
      centralLastPrimeMaxCharge p.val ≤ 17 := by
  decide +kernel

/-- The maximum over the sampled last-prime charge in the finite family
is bounded by its right endpoint in the draw. -/
theorem tail_finiteLastCharge_le {r : ℕ} (member : r ∈ tailLastPrimeFinite) {draw : ℝ}
    (unit : 0 ≤ draw ∧ draw ≤ 1) :
    0 < (tailLastPrimeLabel r : ℝ) / (1 - draw / ((r : ℝ) - 1)) ∧
      (tailLastPrimeLabel r : ℝ) / (1 - draw / ((r : ℝ) - 1)) ≤ 17 := by
  have rLarge : (11 : ℝ) ≤ r := by exact_mod_cast (mem_filter.mp member).2.1
  have rDenominator : 0 < (r : ℝ) - 1 := by linarith only [rLarge]
  have endpoint : 0 < 1 - 1 / ((r : ℝ) - 1) := sub_pos.mpr
    ((div_lt_one rDenominator).mpr (by linarith only [rLarge]))
  have denominator : 1 - 1 / ((r : ℝ) - 1) ≤ 1 - draw / ((r : ℝ) - 1) :=
    sub_le_sub_left (div_le_div_of_nonneg_right unit.2 rDenominator.le) 1
  have chargePos : (0 : ℝ) < (tailLastPrimeLabel r : ℝ) := by
    exact_mod_cast (tail_finiteLastCharge_checked ⟨r, member⟩).1
  have directed : ((centralLastPrimeMaxCharge r : ℚ) : ℝ) ≤ 17 := by
    exact_mod_cast (tail_finiteLastCharge_checked ⟨r, member⟩).2
  refine ⟨div_pos chargePos (endpoint.trans_le denominator), ?_⟩
  calc
    _ ≤ (tailLastPrimeLabel r : ℝ) / (1 - 1 / ((r : ℝ) - 1)) :=
      div_le_div_of_nonneg_left chargePos.le endpoint denominator
    _ = ((centralLastPrimeMaxCharge r : ℚ) : ℝ) := by
      unfold centralLastPrimeMaxCharge centralLastPrimeDensity
      push_cast
      rfl
    _ ≤ _ := directed

#print axioms tail_finiteLastCharge_le

end UnifiedSievePilot
