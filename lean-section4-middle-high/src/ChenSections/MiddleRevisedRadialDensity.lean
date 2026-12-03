import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace ChenSections.MiddleRevised

noncomputable section

/-- The density of the two long logarithms at a fixed sum and fixed gates. -/
def longGateDensity (total leftGate rightGate : ℝ) : ℝ :=
  if leftGate + rightGate < total then
    Real.log ((total - leftGate) * (total - rightGate) / (leftGate * rightGate)) / total
  else 0

private theorem diagonal_density {total gate : ℝ} (gatePos : 0 < gate) (gateLt : gate < total) :
    longGateDensity total gate gate = 2 * max 0 (Real.log ((total - gate) / gate)) / total := by
  have ratioPos : 0 < (total - gate) / gate := div_pos (sub_pos.mpr gateLt) gatePos
  unfold longGateDensity
  split_ifs with above
  · have logNonneg : 0 ≤ Real.log ((total - gate) / gate) :=
      Real.log_nonneg ((le_div_iff₀ gatePos).2 (by linarith))
    rw [max_eq_right logNonneg, ← div_mul_div_comm,
      Real.log_mul ratioPos.ne' ratioPos.ne']
    ring
  · have logNonpos : Real.log ((total - gate) / gate) ≤ 0 :=
      Real.log_nonpos ratioPos.le ((div_le_iff₀ gatePos).2 (by linarith))
    simp [max_eq_left logNonpos]

private theorem diagonal_nonnegative {total gate : ℝ} (totalPos : 0 < total) (gatePos : 0 < gate) :
    0 ≤ longGateDensity total gate gate := by
  by_cases gateLt : gate < total
  · rw [diagonal_density gatePos gateLt]
    exact div_nonneg (mul_nonneg (by norm_num) (le_max_left _ _)) totalPos.le
  · have : ¬ gate + gate < total := by linarith [le_of_not_gt gateLt]
    simp [longGateDensity, this]

/-- The mixed-gate radial density is bounded by the average of the two
diagonal densities, including the region where the mixed density vanishes. -/
theorem longGateDensity_le_diagonal_average {total leftGate rightGate : ℝ}
    (totalPos : 0 < total) (leftPos : 0 < leftGate) (rightPos : 0 < rightGate) :
    longGateDensity total leftGate rightGate ≤
      (longGateDensity total leftGate leftGate + longGateDensity total rightGate rightGate) / 2 := by
  by_cases support : leftGate + rightGate < total
  · have leftLt : leftGate < total := by linarith
    have rightLt : rightGate < total := by linarith
    have leftRatio := div_pos (sub_pos.mpr leftLt) leftPos
    have rightRatio := div_pos (sub_pos.mpr rightLt) rightPos
    rw [show longGateDensity total leftGate rightGate =
      Real.log ((total - leftGate) * (total - rightGate) / (leftGate * rightGate)) / total by
      simp [longGateDensity, support], diagonal_density leftPos leftLt, diagonal_density rightPos rightLt,
      ← div_mul_div_comm,
      Real.log_mul leftRatio.ne' rightRatio.ne']
    calc
      _ ≤ (max 0 (Real.log ((total - leftGate) / leftGate)) +
          max 0 (Real.log ((total - rightGate) / rightGate))) / total :=
        div_le_div_of_nonneg_right (add_le_add (le_max_right _ _) (le_max_right _ _)) totalPos.le
      _ = _ := by ring
  · rw [show longGateDensity total leftGate rightGate = 0 by simp [longGateDensity, support]]
    exact div_nonneg (add_nonneg (diagonal_nonnegative totalPos leftPos)
      (diagonal_nonnegative totalPos rightPos)) (by norm_num)

#print axioms longGateDensity_le_diagonal_average

end

end ChenSections.MiddleRevised
