import SprintCentralVolumeFiniteTheta
import SprintCentralVolumeReciprocal
import SprintCentralAbelMertens

namespace UnifiedSievePilot

open Real Set Finset ChenSections ChenSections.MiddleRevised
open scoped Classical

noncomputable section

private theorem centralVolume_high_fee :
    (3 * log ((10 : ℝ)^9) + 6) / (8 * π * sqrt ((10 : ℝ)^9)) ≤ 0.000092 := by
  have sound := ordinaryRationalLog_sound (input := 10) (scale := 3) (by decide) 12
  have logTen : log (10 : ℝ) ≤ 7 / 3 :=
    (by simpa using sound.2 : log (10 : ℝ) ≤ ((ordinaryRationalLog 10 3 12).2 : ℝ)).trans (by
      have bound : (ordinaryRationalLog 10 3 12).2 ≤ (7 / 3 : ℚ) := by decide +kernel
      simpa only [Rat.cast_div, Rat.cast_ofNat] using
        (Rat.cast_le.mpr bound : ((ordinaryRationalLog 10 3 12).2 : ℝ) ≤ ((7 / 3 : ℚ) : ℝ)))
  have logBound : log ((10 : ℝ)^9) ≤ 21 := by
    rw [log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith only [logTen]
  have sqrtBound := sqrt_le_sqrt (show (31622 : ℝ)^2 ≤ (10 : ℝ)^9 by norm_num)
  rw [sqrt_sq (by norm_num)] at sqrtBound
  have denominator : (24 : ℝ) * 31622 ≤ 8 * π * sqrt ((10 : ℝ)^9) :=
    mul_le_mul (by linarith only [pi_gt_three]) sqrtBound (by norm_num) (by positivity)
  have denominatorPositive : 0 < 8 * π * sqrt ((10 : ℝ)^9) :=
    (by norm_num : (0 : ℝ) < 24 * 31622).trans_le denominator
  apply (div_le_iff₀ denominatorPositive).mpr
  calc
    _ ≤ (69 : ℝ) := by linarith only [logBound]
    _ ≤ (0.000092 : ℝ) * (24 * 31622) := by norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left denominator (by norm_num)

private theorem centralVolume_mass_split {left mid right : ℝ} (first : left ≤ mid)
    (second : mid ≤ right) :
    reciprocalPrimeMass left right = reciprocalPrimeMass left mid + reciprocalPrimeMass mid right := by
  have whole := centralHarmonicPrefix_add_mass (first.trans second)
  have lower := centralHarmonicPrefix_add_mass first
  have upper := centralHarmonicPrefix_add_mass second
  linarith only [whole, lower, upper]

private theorem centralVolume_anchor_reciprocal [GeneralizedRiemannHypothesis]
    {right : ℝ} (lower : 16384 ≤ right) (thetaAnchor : 16254 ≤ Chebyshev.theta 16384) :
    reciprocalPrimeMass 16384 right ≤ log (log right) - log (log 16384) + 0.002982 := by
  by_cases finite : right ≤ (10 : ℝ)^9
  · exact (centralVolume_finite_reciprocal lower finite thetaAnchor).trans (by linarith)
  have crossing : (10 : ℝ)^9 ≤ right := le_of_lt (lt_of_not_ge finite)
  have small := centralVolume_finite_reciprocal (show (16384 : ℝ) ≤ (10 : ℝ)^9 by norm_num)
    le_rfl thetaAnchor
  have high := reciprocalPrimeMass_le_of_schoenfeld (left := (10 : ℝ)^9)
    (by norm_num) crossing (fun x member => centralAbel_theta_schoenfeld member.1)
  rw [centralVolume_mass_split (show (16384 : ℝ) ≤ (10 : ℝ)^9 by norm_num) crossing]
  linarith only [small, high, centralVolume_high_fee]

/-- Actual product lower bound beyond the finite grid. The anchor hypotheses
are the two directed finite checks at 16384. -/
theorem centralOrdinaryVolume_above_anchor [GeneralizedRiemannHypothesis]
    {right : ℝ} (lower : 16384 ≤ right)
    (anchorVolume : (0.74062 : ℝ) ≤ ordinaryPrimeVolumeBefore 16384 * log 16384)
    (thetaAnchor : 16254 ≤ Chebyshev.theta 16384) :
    (0.73828125 : ℝ) ≤ ordinaryPrimeVolumeBefore right * log right := by
  have composite : ¬Nat.Prime 16384 := by
    intro prime
    rcases prime.eq_two_or_odd with equal | ⟨half, odd⟩ <;> omega
  have shifted := centralVolume_shifted_reciprocal_le (anchor := 16384)
    (by norm_num) composite (by exact_mod_cast lower)
  have reciprocal := centralVolume_anchor_reciprocal lower thetaAnchor
  have sumBound : (∑ p ∈ centralVolumePrimesBefore right \ centralVolumePrimesBefore 16384,
      1 / ((p : ℝ) - 2)) ≤ log (log right) - log (log 16384) + 0.00311 := by
    norm_num only [Nat.cast_ofNat] at shifted
    linarith only [shifted, reciprocal]
  have product := centralOrdinaryVolume_of_suffix (by norm_num : (1 : ℝ) < 16384) lower sumBound
  have expLower : (0.99689 : ℝ) ≤ exp (-0.00311) := by
    linarith only [Real.add_one_le_exp (-0.00311 : ℝ)]
  calc
    _ ≤ (0.99689 : ℝ) * 0.74062 := by norm_num
    _ ≤ _ := (mul_le_mul expLower anchorVolume (by norm_num) (exp_pos _).le).trans product

/-- One exact finite volume grid and two anchor checks suffice to certify
the article's cutoff for every middle-range length. -/
theorem central_cutoff_of_finite_grid_and_anchor [GeneralizedRiemannHypothesis] {length : ℝ}
    (lower : 90 ≤ length)
    (grid : ∀ x ∈ Icc (4500 : ℝ) 16384, 0.73828125 ≤ ordinaryPrimeVolumeBefore x * log x)
    (anchorVolume : (0.74062 : ℝ) ≤ ordinaryPrimeVolumeBefore 16384 * log 16384)
    (thetaAnchor : 16254 ≤ Chebyshev.theta 16384) :
    25.2 / length ≤ ordinaryPrimeVolumeBefore (exp ((3 / 32) * length)) / (5 / 16) := by
  have logAtLeft : log (4500 : ℝ) ≤ 135 / 16 := by
    have sound := ordinaryRationalLog_sound (input := 4500) (scale := 12) (by decide) 12
    exact (by simpa using sound.2 : log (4500 : ℝ) ≤ ((ordinaryRationalLog 4500 12 12).2 : ℝ)).trans
      (by
        have bound : (ordinaryRationalLog 4500 12 12).2 ≤ (135 / 16 : ℚ) := by decide +kernel
        simpa only [Rat.cast_div, Rat.cast_ofNat] using
          (Rat.cast_le.mpr bound : ((ordinaryRationalLog 4500 12 12).2 : ℝ) ≤ ((135 / 16 : ℚ) : ℝ)))
  have physicalLower : (4500 : ℝ) ≤ exp ((3 / 32) * length) :=
    (log_le_iff_le_exp (by norm_num)).1 (logAtLeft.trans (by linarith only [lower]))
  have normalized : (0.73828125 : ℝ) ≤ ordinaryPrimeVolumeBefore (exp ((3 / 32) * length)) *
      log (exp ((3 / 32) * length)) := by
    by_cases within : exp ((3 / 32) * length) ≤ 16384
    · exact grid _ ⟨physicalLower, within⟩
    · exact centralOrdinaryVolume_above_anchor (le_of_lt (lt_of_not_ge within)) anchorVolume thetaAnchor
  rw [log_exp] at normalized
  exact central_cutoff_of_actual_volume (by linarith only [lower]) normalized

#print axioms centralOrdinaryVolume_above_anchor
#print axioms central_cutoff_of_finite_grid_and_anchor

end

end UnifiedSievePilot
