import PilotZetaCountIndex
import PilotFinitePsiBillion
import RSBounds.BacklundHighCount

namespace ChenSections.PilotZetaSmoothing

open Real TernaryGoldbach.RSBounds.Rosser1941

/-- The actual smoothed zero mass with Rosser's verified analytic high-range count. -/
theorem xiWindowZeroMass_upper [GeneralizedRiemannHypothesis] (T : ℝ) (lower : 100 ≤ T) :
    xiWindowZeroMass T ≤ 2 * (Real.log T ^ 2 / (4 * π) +
      (1 - Real.log (2 * π)) / (2 * π) * Real.log T + 0.65) := by
  refine xiWindowZeroMass_upper_of_count (xiAbsoluteCount_le_of_rosser ?_) lower
  intro height threshold
  simpa only [positiveZeroCount, zetaCountSummand] using zero_count_bounds_high height threshold

/-- The explicit actual ψ bound at and above the pilot finite cutoff. -/
theorem pilot_explicit_psi_at_least_one_billion [GeneralizedRiemannHypothesis] (x : ℝ)
    (lower : 10^9 ≤ x) :
    |Chebyshev.psi x - x| ≤ sqrt x * (log x ^ 2 / (8 * π) - 0.2985 * log x + 4.64) :=
  Schoenfeld.psi_explicit_at_least_one_billion_of_zero_estimates smoothedPsi_via_integrated
    xiWindowZeroMass_nonneg xiWindowZeroMass_upper lower

/-- The actual high θ estimate used by both switches in the pilot. -/
theorem pilot_theta_high_to_one_trillion [GeneralizedRiemannHypothesis] (x : ℝ)
    (lower : 10^9 ≤ x) (upper : x ≤ 10^12) :
    |Chebyshev.theta x - x| ≤ sqrt x * log x ^ 2 / (8 * π) :=
  MiddleRevised.pilot_theta_high_to_one_trillion_of_psi pilot_explicit_psi_at_least_one_billion x lower upper

#print axioms xiWindowZeroMass_upper
#print axioms pilot_explicit_psi_at_least_one_billion
#print axioms pilot_theta_high_to_one_trillion

end ChenSections.PilotZetaSmoothing
