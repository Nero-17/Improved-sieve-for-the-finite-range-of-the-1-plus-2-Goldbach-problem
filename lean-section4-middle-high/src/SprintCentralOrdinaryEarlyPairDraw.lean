import SprintCentralOrdinaryEarlyPairPhysical

namespace UnifiedSievePilot

open Real Finset ChenSections

noncomputable section

/-- The actual retained large marked triples obey the checked frozen weight
at every true last-coordinate draw. -/
theorem centralEarly_markedLargeTriple_average_pointwise [GeneralizedRiemannHypothesis]
    {N r : ℕ} (lower : 90 ≤ log (N : ℝ)) (upper : log (N : ℝ) ≤ 108)
    (rSupport : r ∈ tailLastPrimeFinite) (sample : ℕ → ℝ)
    (draw : ∀ p, 0 ≤ sample p ∧ sample p ≤ 1) :
    let length := log (N : ℝ)
    let cutoff := exp (centralEarlyThresholdAt length r)
    (((tailDistributionMarkedTriples N r sample).filter fun entry => cutoff < (entry.1 : ℝ)).card : ℝ) ≤
      centralOrdinaryEarlyDrawCutoff length r (sample r) * centralEarlyFrozenPairCost length r := by
  classical
  intro length cutoff
  let charge : ℝ := (tailLastPrimeLabel r : ℝ) / (1 - (centralLastPrimeDensity r : ℝ) * sample r)
  have slope : (centralEarlyTestedSlope : ℝ) = ((19 / 40) / 0.9963 : ℝ) := by
    unfold centralEarlyTestedSlope
    push_cast
    rfl
  have cutoffFormula :
      centralOrdinaryEarlyDrawCutoff length r (sample r) =
        exp ((centralEarlyTestedSlope : ℝ) * length - charge) := by
    rw [slope]
    rfl
  have chargeLe : charge ≤ (centralLastPrimeMaxCharge r : ℝ) := by
    have compared := centralOrdinary_early_drawCutoff_log (length := length) rSupport (draw r)
    rw [cutoffFormula, log_exp, ← slope] at compared
    linarith only [compared]
  have maximumNN : 0 ≤ centralLastPrimeMaxCharge r := by
    apply (Rat.cast_nonneg (K := ℝ)).mp
    have lastLarge : (11 : ℝ) ≤ r := by exact_mod_cast (mem_filter.mp rSupport).2.1
    have diff : 0 < (r : ℝ) - 1 := by linarith only [lastLarge]
    have reciprocal : 1 / ((r : ℝ) - 1) < 1 :=
      (div_lt_one diff).mpr (by linarith only [lastLarge])
    unfold centralLastPrimeMaxCharge centralLastPrimeDensity
    push_cast
    rw [centralLastPrime_label_eq]
    exact div_nonneg (div_nonneg (by norm_num) (mul_nonneg (by norm_num) (ordinaryPrimeVolumeBefore_pos _).le))
      (sub_nonneg.mpr reciprocal.le)
  have raw := centralEarly_markedLargeTriple_charge_pointwise lower upper rSupport sample draw maximumNN
    chargeLe (centralOrdinary_early_drawCharge_le_label lower upper rSupport sample (draw r))
  dsimp only at raw
  rw [exp_neg, ← div_eq_mul_inv] at raw
  rw [cutoffFormula]
  simpa only [mul_comm] using (div_le_iff₀ (exp_pos _)).mp raw

#print axioms centralEarly_markedLargeTriple_average_pointwise

end
end UnifiedSievePilot
