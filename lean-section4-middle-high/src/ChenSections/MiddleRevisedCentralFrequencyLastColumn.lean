import ChenSections.MiddleRevisedCentralFrequencyFrozenUpper

namespace ChenSections.MiddleRevised

open Finset Real Section4Windows Section4Spectrum

noncomputable section

/-- The actual final high-conductor column `H+K` has one affine logarithmic bound. -/
theorem commonFrequency_high_lastColumn_le [GeneralizedRiemannHypothesis]
    {q N : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (conductor : 1 < χ.conductor)
    (NPos : 0 < N) {freeze longCharge upperCharge longSlope upperSlope : ℝ}
    (freezeLower : 90 ≤ freeze) (anchor : freeze ≤ log (N : ℝ))
    (modulusBound : (q : ℝ) ≤ 105 * upperSwitchSelbergLevel (log (N : ℝ)) ^ 2)
    (longChargeNonneg : 0 ≤ longCharge) (upperChargeNonneg : 0 ≤ upperCharge)
    (longChargeBound : commonFrequencyFrozenLongCharge freeze freezeLower ≤ longCharge)
    (upperChargeBound : commonFrequencyFrozenUpperCharge freeze freezeLower ≤ upperCharge)
    (longSlopeBound : commonFrequencyFrozenLongSlope freeze ≤ longSlope)
    (upperSlopeBound : commonFrequencyFrozenUpperSlope freeze ≤ upperSlope) (height : ℝ) :
    let lengthLower := freezeLower.trans anchor
    let ell := log (105 * upperSwitchSelbergLevel (log (N : ℝ)) ^ 2)
    ‖primeColumn ((range N).filter Nat.Prime)
      (fun x => (commonFrequencyLongWindow lengthLower).ramp x + (commonFrequencyUpperWindow lengthLower).ramp x)
      height χ‖ ≤
      (longCharge + 7.322 * longSlope + upperCharge + 1.326 * upperSlope) +
        (longSlope + upperSlope) * (ell + log (4 + |height|)) := by
  intro lengthLower ell
  let long := commonFrequencyLongWindow lengthLower
  let upper := commonFrequencyUpperWindow lengthLower
  have qPos : 0 < q := NeZero.pos q
  have heightNonneg : 0 ≤ log (4 + |height|) := log_nonneg (by linarith only [abs_nonneg height])
  have χLogNonneg : 0 ≤ log (χ.conductor : ℝ) := log_nonneg (by exact_mod_cast conductor.le)
  have χLogLe : log (χ.conductor : ℝ) ≤ ell :=
    log_le_log (Nat.cast_pos.mpr (zero_lt_one.trans conductor))
      ((Nat.cast_le.mpr (Nat.le_of_dvd qPos χ.conductor_dvd_level)).trans modulusBound)
  have modulusLog : log ((q * 1 : ℕ) : ℝ) ≤ 2 * log (N : ℝ) + log 105 := by
    simpa only [Nat.mul_one] using commonFrequency_log_physicalModulus_le lengthLower qPos modulusBound
  have H := commonFrequency_long_column_le χ conductor NPos (excluded := 1) (by decide) freezeLower anchor
    modulusLog longChargeNonneg longChargeBound height
  have K := commonFrequency_upper_column_le χ conductor NPos (excluded := 1) (by decide) freezeLower anchor
    modulusLog upperChargeNonneg upperChargeBound height
  have longSlopeNonneg := (commonFrequency_frozenLongSlope_nonneg freezeLower).trans longSlopeBound
  have upperSlopeNonneg := (commonFrequency_frozenUpperSlope_nonneg freezeLower).trans upperSlopeBound
  have prune (w : Window) : commonFrequencyPrunedPrimeColumn w χ N 1 height =
      primeColumn ((range N).filter Nat.Prime) w.ramp height χ := by
    simp [commonFrequencyPrunedPrimeColumn, primeColumn, LowerSwitchedProofMellin.column,
      LowerSwitchedProofMellin.critical, mul_assoc, mul_comm, add_comm, neg_add_rev]
  have split : primeColumn ((range N).filter Nat.Prime) (fun x => long.ramp x + upper.ramp x) height χ =
      commonFrequencyPrunedPrimeColumn long χ N 1 height + commonFrequencyPrunedPrimeColumn upper χ N 1 height := by
    rw [prune long, prune upper]
    unfold primeColumn
    simp only [Complex.ofReal_add, add_mul, Finset.sum_add_distrib]
  have slopeAdjust (constant frozen slope : ℝ) (constantNonneg : 0 ≤ constant) (frozenLe : frozen ≤ slope)
      (slopeNonneg : 0 ≤ slope) :
      frozen * (constant + (log (χ.conductor : ℝ) + log (4 + |height|))) ≤
        slope * (constant + (ell + log (4 + |height|))) :=
    (mul_le_mul_of_nonneg_right frozenLe (by positivity)).trans
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl (add_le_add χLogLe le_rfl)) slopeNonneg)
  change ‖primeColumn ((range N).filter Nat.Prime) (fun x => long.ramp x + upper.ramp x) height χ‖ ≤ _
  rw [split]
  refine (norm_add_le _ _).trans ((add_le_add H K).trans ?_)
  have HBound := slopeAdjust 7.322 _ _ (by norm_num) longSlopeBound longSlopeNonneg
  have KBound := slopeAdjust 1.326 _ _ (by norm_num) upperSlopeBound upperSlopeNonneg
  linarith only [HBound, KBound]

#print axioms commonFrequency_high_lastColumn_le

end

end ChenSections.MiddleRevised
