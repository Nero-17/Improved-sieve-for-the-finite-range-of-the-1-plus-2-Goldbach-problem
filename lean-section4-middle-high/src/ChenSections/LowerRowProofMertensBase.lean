import ChenSections.EulerGamma
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace ChenSections.LowerRowProof
open Real Finset
noncomputable section

/-- The prime-series expression for the Meissel--Mertens constant. -/
def meisselMertensConstant : ℝ := eulerMascheroniConstant +
  ∑' p : ℕ, if p.Prime then log (1-1/(p:ℝ)) + 1/p else 0

def primeLoss (p : ℕ) : ℝ :=
  if p.Prime then -log (1-1/(p:ℝ)) - 1/p else 0

theorem loss_bounds (p : ℕ) :
    0 ≤ primeLoss p ∧ primeLoss p ≤ 2*(1/(p:ℝ)^2) := by
  unfold primeLoss
  by_cases h : p.Prime
  · rw [if_pos h]
    have hp : (2:ℝ) ≤ p := by exact_mod_cast h.two_le
    have hpos : 0 < (p:ℝ) := by linarith
    have hd : 0 < 1-1/(p:ℝ) := sub_pos.mpr ((div_lt_one hpos).mpr (by linarith))
    have hl := Real.log_le_sub_one_of_pos hd
    have hu := Real.log_le_sub_one_of_pos (inv_pos.mpr hd)
    rw [Real.log_inv] at hu
    constructor
    · linarith
    · calc
        _ ≤ (1-1/(p:ℝ))⁻¹-1-1/p := by linarith
        _ = 1/((p:ℝ)*(p-1)) := by field_simp [ne_of_gt hpos,show (p:ℝ)-1≠0 by linarith]; ring
        _ ≤ 2*(1/(p:ℝ)^2) := by
          apply (div_le_iff₀ (mul_pos hpos (by linarith : 0<(p:ℝ)-1))).2
          field_simp
          nlinarith [mul_nonneg (sub_nonneg.mpr hp) hpos.le]
  · simp [h]

theorem loss_summable : Summable primeLoss :=
  Summable.of_nonneg_of_le (fun p => (loss_bounds p).1) (fun p => (loss_bounds p).2)
    ((Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)).mul_left 2)

end
end ChenSections.LowerRowProof
