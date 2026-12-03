import SprintCentralSieve
import SprintTailComparison

namespace UnifiedSievePilot

open Real Finset

noncomputable section

private theorem central_cubic_le_exp {argument : ℝ} (nonnegative : 0 ≤ argument) :
    centralCubicTaylor argument ≤ exp argument := by
  have series := Real.sum_le_exp_of_nonneg nonnegative 4
  norm_num [Finset.sum_range_succ, Nat.factorial] at series
  convert series using 1 <;> unfold centralCubicTaylor <;> ring

/-- The shared analytic switched estimate yields the cubic allowance
throughout the manuscript's middle range. -/
theorem central_switched_exponential_le_cubic {length : ℝ} (lower : 90 ≤ length) :
    sprintTailSwitchedExponential length ≤ centralSwitchedPrice length := by
  have lengthPositive : 0 < length := by linarith only [lower]
  have estimate (rate numerator : ℝ) (rateNonnegative : 0 ≤ rate) (numeratorNonnegative : 0 ≤ numerator) :
      numerator / exp (rate * (length - 90)) ≤ numerator / centralCubicTaylor (rate * (length - 90)) := by
    have argumentNonnegative : 0 ≤ rate * (length - 90) := mul_nonneg rateNonnegative (sub_nonneg.mpr lower)
    have positive : 0 < centralCubicTaylor (rate * (length - 90)) := by
      unfold centralCubicTaylor
      positivity
    exact div_le_div_of_nonneg_left numeratorNonnegative positive (central_cubic_le_exp argumentNonnegative)
  have long := estimate (3 / 64) (0.001193 * (90 / length)) (by norm_num) (by positivity)
  have narrow := estimate 0.0141 0.004671 (by norm_num) (by norm_num)
  have wide := estimate 0.105 0.005212 (by norm_num) (by norm_num)
  have rearrange :
      (0.001193 * 90) / (length * exp ((3 / 64) * (length - 90))) =
        0.001193 * (90 / length) / exp ((3 / 64) * (length - 90)) := by
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  have radial :
      (1.78108 * (3 / 32)) * ((0.27629 * length - 1.345) /
        ((1 - 0.000222) * (0.2375 * length - 1.465))) =
      1.78108 * (3 / 32) * (0.27629 * length - 1.345) /
        ((1 - 0.000222) * (0.2375 * length - 1.465)) :=
    (mul_div_assoc _ _ _).symm
  unfold sprintTailSwitchedExponential centralSwitchedPrice sprintTailRadial
  rw [rearrange, radial, show 3 * (length - 90) / 64 = (3 / 64) * (length - 90) by ring]
  linarith only [long, narrow, wide]

#print axioms central_switched_exponential_le_cubic

end

end UnifiedSievePilot
