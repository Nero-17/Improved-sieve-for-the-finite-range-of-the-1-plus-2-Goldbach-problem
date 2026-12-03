import SprintCentralAbelActualLow
import SprintCentralAbelMertens
import SwitchedLongErrorProfile

namespace UnifiedSievePilot

open ChenSections ChenSections.MiddleRevised ChenSections.LowerRowProof MeasureTheory Real Set

noncomputable section

/-- The fixed ordinary low mark band reaches the sharp analytic θ range at
its upper endpoint. -/
theorem centralMarkedRightEndpoint_defect [GeneralizedRiemannHypothesis] {length : ℝ}
    (lower : 90 ≤ length) :
    |centralHarmonicPrefix (exp ((21 / 80) * length)) -
        log ((21 / 80) * length) - meisselMertensConstant| ≤
      0.13 * ((21 / 80) * length) * exp (-((21 / 80) * length) / 2) := by
  have logLower : (189 / 8 : ℝ) ≤ (21 / 80) * length := by linarith only [lower]
  have high : (10 : ℝ)^9 ≤ exp ((21 / 80) * length) := by
    apply (log_le_iff_le_exp (by positivity)).mp
    rw [log_pow]
    norm_num
    linarith only [logLower, switchedPilot_longLogTen.2]
  exact centralHarmonicPrefix_abs_defect_exp high logLower

/-- Upper ordinary harmonic discrepancy across any central low-mark suffix,
given the genuine one-sided short-prefix lower estimate. -/
theorem centralHarmonic_low_suffix_le [GeneralizedRiemannHypothesis] {length start shortFee : ℝ}
    (lower : 90 ≤ length) (ordered : start ≤ exp ((21 / 80) * length))
    (shortDefect : -shortFee ≤ centralHarmonicPrefix start - log (log start) - meisselMertensConstant) :
    reciprocalPrimeMass start (exp ((21 / 80) * length)) ≤
      log (log (exp ((21 / 80) * length))) - log (log start) +
        (shortFee + 0.13 * ((21 / 80) * length) * exp (-((21 / 80) * length) / 2)) := by
  have right := (abs_le.mp (centralMarkedRightEndpoint_defect lower)).2
  rw [centralHarmonicPrefix_add_mass ordered] at right
  rw [log_exp]
  linarith only [right, shortDefect]

/-- The exact physical open and closed suffix bounds with the absolute
right-endpoint θ error and the uniform lower discrepancy on the left. -/
theorem centralMarkedPrimeMeasure_suffixes_of_shortDefect [GeneralizedRiemannHypothesis]
    {N : ℕ} {shortFee : ℝ} (lower : 90 ≤ log (N : ℝ))
    (shortDefect : ∀ start ∈ Icc (exp ((3 / 32) * log (N : ℝ))) (exp ((21 / 80) * log (N : ℝ))),
      -shortFee ≤ centralHarmonicPrefix start - log (log start) - meisselMertensConstant) :
    let fee := (shortFee + 0.13 * ((21 / 80) * log (N : ℝ)) *
      exp (-((21 / 80) * log (N : ℝ)) / 2) + 1 / (exp ((3 / 32) * log (N : ℝ)) - 1)) / 2
    (∀ start ∈ Icc (3 / 32 : ℝ) (21 / 80),
      (centralMarkedPrimeMeasure N).real (Ioc start (21 / 80)) ≤
        centralMarkedContinuousMeasure.real (Ioc start (21 / 80)) + fee) ∧
    (∀ start ∈ Ioc (3 / 32 : ℝ) (21 / 80),
      (centralMarkedPrimeMeasure N).real (Icc start (21 / 80)) ≤
        centralMarkedContinuousMeasure.real (Icc start (21 / 80)) + fee) := by
  exact centralMarkedPrimeMeasure_suffixes_of_harmonic (by linarith only [lower])
    (fun start member => centralHarmonic_low_suffix_le lower member.2 (shortDefect start member))

#print axioms centralMarkedRightEndpoint_defect
#print axioms centralMarkedPrimeMeasure_suffixes_of_shortDefect

end
end UnifiedSievePilot
