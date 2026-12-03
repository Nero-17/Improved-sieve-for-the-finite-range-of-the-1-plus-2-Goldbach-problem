import SprintCentralOrdinaryCutoffHarmonic
import SprintCentralOrdinaryLastPrimeMass

namespace UnifiedSievePilot

open Finset Real ChenSections ChenSections.MiddleRevised ChenSections.SectionFour
open scoped BigOperators

open private centralOrdinary_cutoff_right_defect from SprintCentralOrdinaryCutoffHarmonic

noncomputable section

theorem centralOrdinary_lastPrimePrefix_eq (prime : ℕ) :
    (tailLastPrimeReciprocalPrefix prime : ℝ) = centralHarmonicPrefix (prime : ℝ) := by
  unfold tailLastPrimeReciprocalPrefix centralHarmonicPrefix
  rw [Nat.floor_natCast, sum_filter, Rat.cast_sum]
  rw [show range (prime + 1) = Icc 0 prime by
    ext number
    simp only [mem_range, Finset.mem_Icc, zero_le, true_and]
    omega]
  refine sum_congr rfl (fun number _ => ?_)
  split <;> simp_all

/-- The physical predecessor harmonic sum has the same last-prime
coordinate used in the checked finite mass table. -/
theorem centralOrdinary_latePredecessorMass [GeneralizedRiemannHypothesis]
    {length : ℝ} (lower : 108 ≤ length) (last : ℕ)
    (inside : (last : ℝ) ≤ exp ((3 / 32) * length)) :
    reciprocalPrimeMass (last : ℝ) (exp ((3 / 32) * length)) ≤
      log ((3 / 32) * length) + 0.26282 - (tailLastPrimeReciprocalPrefix last : ℝ) := by
  have defect := centralOrdinary_cutoff_right_defect
    (show (81 / 8 : ℝ) ≤ (3 / 32) * length by linarith only [lower])
  change centralHarmonicPrefix (exp ((3 / 32) * length)) -
    log ((3 / 32) * length) - 0.26157 ≤ 0.00125 at defect
  rw [centralOrdinary_lastPrimePrefix_eq]
  linarith only [centralHarmonicPrefix_add_mass inside, defect]

/-- The tail's reciprocal coordinate can be enlarged at the fixed
last-prime threshold 251 without a second asymptotic constant. -/
theorem centralOrdinary_latePredecessorMass_tail [GeneralizedRiemannHypothesis]
    {length : ℝ} (lower : 108 ≤ length) {last : ℕ}
    (large : 251 ≤ last) (inside : (last : ℝ) ≤ exp ((3 / 32) * length)) :
    reciprocalPrimeMass (last : ℝ) (exp ((3 / 32) * length)) ≤
      log (((3 / 32) * exp 0.0014 / log (251 : ℝ)) * length) := by
  have leftLarge : (251 : ℝ) ≤ last := Nat.cast_le.mpr large
  have massNonnegative : 0 ≤ reciprocalPrimeMass (251 : ℝ) (last : ℝ) := by
    unfold reciprocalPrimeMass
    exact sum_nonneg (fun _ _ => by positivity)
  have cmp := centralHarmonicPrefix_add_mass leftLarge
  have anchor : log (log (251 : ℝ)) + 0.26282 ≤ (tailLastPrimeReciprocalPrefix 251 : ℝ) := by
    have log251 : log (251 : ℝ) ≤ 5.53 := by
      have bounds := ordinaryRationalLog_sound (input := 251) (scale := 7) (by decide) 12
      have ratio : (ordinaryRationalLog 251 7 12).2 ≤ (5.53 : ℚ) := by decide +kernel
      exact bounds.2.trans (by simpa only [Rat.cast_ofScientific] using (Rat.cast_le (K := ℝ)).mpr ratio)
    have log553 : log (5.53 : ℝ) ≤ 1.711 := by
      have upper := (ordinaryRationalLog_sound (input := 553) (scale := 9) (by decide) 12).2
      have lower := (ordinaryRationalLog_sound (input := 100) (scale := 6) (by decide) 12).1
      have ratio : (ordinaryRationalLog 553 9 12).2 - (ordinaryRationalLog 100 6 12).1 ≤ (1.711 : ℚ) := by decide +kernel
      rw [show (5.53 : ℝ) = 553 / 100 by norm_num, log_div (by norm_num) (by norm_num)]
      have cast : ((ordinaryRationalLog 553 9 12).2 : ℝ) - ((ordinaryRationalLog 100 6 12).1 : ℝ) ≤ 1.711 := by
        simpa only [Rat.cast_sub, Rat.cast_ofScientific] using (Rat.cast_le (K := ℝ)).mpr ratio
      exact (sub_le_sub
        (show log (553 : ℝ) ≤ ((ordinaryRationalLog 553 9 12).2 : ℝ) from upper)
        (show ((ordinaryRationalLog 100 6 12).1 : ℝ) ≤ log (100 : ℝ) from lower)).trans cast
    have estimate := (log_le_log (log_pos (by norm_num : (1 : ℝ) < 251)) log251).trans log553
    have sumLower : (1.9836 : ℝ) ≤ (tailLastPrimeReciprocalPrefix 251 : ℝ) := by
      have rational : (1.9836 : ℚ) ≤ tailLastPrimeReciprocalPrefix 251 := by decide +kernel
      simpa only [Rat.cast_ofScientific] using (Rat.cast_le (K := ℝ)).mpr rational
    linarith only [estimate, sumLower]
  have basePositive : (0 : ℝ) < (3 / 32) * length := by linarith only [lower]
  have logPositive : 0 < log (251 : ℝ) := log_pos (by norm_num)
  have endpoint :
      log (((3 / 32) * exp 0.0014 / log (251 : ℝ)) * length) =
      log ((3 / 32) * length) + 0.0014 - log (log (251 : ℝ)) := by
    rw [show (((3 / 32 : ℝ) * exp 0.0014 / log (251 : ℝ)) * length) =
      (((3 / 32) * length) * exp 0.0014) / log (251 : ℝ) by ring,
      log_div (mul_ne_zero basePositive.ne' (exp_ne_zero _)) logPositive.ne',
      log_mul basePositive.ne' (exp_ne_zero _), log_exp]
  have price := centralOrdinary_latePredecessorMass lower last inside
  rw [centralOrdinary_lastPrimePrefix_eq] at price anchor
  rw [endpoint]
  linarith only [price, anchor, cmp, massNonnegative]

#print axioms centralOrdinary_latePredecessorMass
#print axioms centralOrdinary_latePredecessorMass_tail

end
end UnifiedSievePilot



