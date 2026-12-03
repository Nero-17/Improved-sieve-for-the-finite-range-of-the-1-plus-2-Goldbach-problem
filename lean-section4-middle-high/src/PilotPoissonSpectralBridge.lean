import PilotPoissonChernoff
import SwitchedSpectralFourth

namespace UnifiedSievePilot

open ChenSections.MiddleRevised Real

/-- The spectral box uses the same fourth-moment budget with the common
two-width mass factored out before the finite conductor sum. -/
theorem pilotPoissonChernoff_eq_switchedSpectralFourth {k f slope intercept mass charge : ℝ}
    (positive : 0 < f) :
    r009PoissonFourthPowerBound k f slope intercept charge mass =
      ((1 + 4 / sqrt 3) / 13) *
        switchedSpectralFourth k (log f) slope intercept mass charge := by
  unfold r009PoissonFourthPowerBound switchedSpectralFourth
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4.72), Real.rpow_def_of_pos positive,
    mul_pow, ← Real.exp_nat_mul]
  norm_num only [Nat.cast_ofNat, mul_one]
  rw [show log (118 / 25 : ℝ) * (3 * k) = 3 * k * log (118 / 25) by ring,
    show log f * (4 * k) = (4 * k) * log f by ring,
    Real.exp_sub, Real.exp_add, Real.exp_add]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

#print axioms pilotPoissonChernoff_eq_switchedSpectralFourth

end UnifiedSievePilot
