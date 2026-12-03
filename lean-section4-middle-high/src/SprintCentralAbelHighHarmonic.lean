import SprintCentralAbelLowBudget
import SprintCentralAbelDensityBudget

namespace UnifiedSievePilot

open ChenSections ChenSections.MiddleRevised ChenSections.LowerRowProof Real

/-- Uniform genuine harmonic-prefix control on every high mark above the
central band boundary. -/
theorem centralHarmonicPrefix_high_defect [GeneralizedRiemannHypothesis] {length start : ℝ}
    (lengthLower : 90 ≤ length) (startLower : (21 / 80) * length ≤ start) :
    |centralHarmonicPrefix (exp start) - log start - meisselMertensConstant| ≤
      0.13 * ((21 / 80) * length) * exp (-((21 / 80) * length) / 2) := by
  have logLower : (189 / 8 : ℝ) ≤ start := (by linarith only [lengthLower] :
    (189 / 8 : ℝ) ≤ (21 / 80) * length).trans startLower
  have high : (10 : ℝ)^9 ≤ exp start := by
    apply (log_le_iff_le_exp (by positivity)).mp
    rw [log_pow]
    norm_num
    linarith only [logLower, switchedPilot_longLogTen.2]
  have raw := centralHarmonicPrefix_abs_defect_exp high logLower
  have order := centralAbel_density_antitone (by linarith only [lengthLower] :
    (2 : ℝ) ≤ (21 / 80) * length) startLower
  exact raw.trans (by linarith only [order])

/-- Every open-left high marked prime interval has two signed endpoint
allowances, in the original manuscript's unweighted reciprocal units. -/
theorem centralHarmonic_high_interval_le [GeneralizedRiemannHypothesis] {length left right : ℝ}
    (lengthLower : 90 ≤ length) (leftLower : (21 / 80) * length ≤ left)
    (ordered : left ≤ right) :
    reciprocalPrimeMass (exp left) (exp right) ≤ log right - log left +
      2 * (0.13 * ((21 / 80) * length) * exp (-((21 / 80) * length) / 2)) := by
  have lower := (abs_le.mp (centralHarmonicPrefix_high_defect lengthLower leftLower)).1
  have upper := (abs_le.mp (centralHarmonicPrefix_high_defect lengthLower (leftLower.trans ordered))).2
  rw [centralHarmonicPrefix_add_mass (exp_le_exp.mpr ordered)] at upper
  linarith only [lower, upper]

#print axioms centralHarmonicPrefix_high_defect
#print axioms centralHarmonic_high_interval_le

end UnifiedSievePilot
