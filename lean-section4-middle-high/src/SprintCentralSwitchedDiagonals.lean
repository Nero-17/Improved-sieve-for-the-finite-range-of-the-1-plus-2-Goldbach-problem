import SprintTailSwitchedLegacyDiagonal
import SprintTailSwitchedRadialReciprocal
import SprintCentralAbelMertens

namespace ChenSections.MiddleRevised

open Real Set Finset MeasureTheory SectionFour Section4Spectrum intervalIntegral UnifiedSievePilot
  ChenSections.LowerRowProof
open private commonFrequencyRiseSquare commonFrequency_riseSquare_continuous commonFrequency_riseSquare_bounds
  commonFrequency_riseSquare_mono commonFrequency_riseSquare_integral_le commonFrequency_longMass_to_rise
  from SprintTailSwitchedLegacyDiagonal

private theorem centralSwitched_fee_small {cutoff : ℝ} (lower : 29 ≤ cutoff) :
    sprintTailRadialReciprocalFee cutoff ≤ 0.000008 := by
  have anchor : (1812500 : ℝ) ≤ exp 14.5 := by
    have bound := (ordinaryRationalExp_sound (argument := (14.5 : ℚ)) (scale := 16) (terms := 10)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
    norm_num [ordinaryRationalExp, Finset.sum_range_succ, Nat.factorial] at bound
    linarith only [bound]
  have atAnchor : sprintTailRadialReciprocalFee 29 ≤ 0.000008 := by
    unfold sprintTailRadialReciprocalFee
    rw [show -(29 : ℝ) / 2 = -14.5 by norm_num, exp_neg, ← div_eq_mul_inv]
    apply (div_le_iff₀ (exp_pos _)).mpr
    linarith only [anchor]
  exact (sprintTailRadialReciprocalFee_antitone
    (show (29 : ℝ) ∈ Set.Ici (2 : ℝ) by norm_num)
    (show cutoff ∈ Set.Ici (2 : ℝ) from (by norm_num : (2 : ℝ) ≤ 29).trans lower) lower).trans atAnchor

/-- The true squared long ramp in the freeze-90 spectral large sieve. -/
theorem centralSwitched_longDiagonal_le [GeneralizedRiemannHypothesis] {N : ℕ}
    (lower : 90 ≤ log (N : ℝ)) :
    (∑ p ∈ commonFrequencyLongDifferencePrimes N,
      ((commonFrequencyLongWindow lower).ramp (log (p : ℝ)) -
        (commonFrequencyUpperWindow lower).ramp (log (p : ℝ))) ^ 2 / (p : ℝ)) ≤ 0.31306 := by
  let length := log (N : ℝ)
  let left := (31 / 96) * length
  let upper := (29 / 64) * length + 1 / 160 + 1 / 5
  let width := length / 64
  have lengthPos : 0 < length := by unfold length; linarith only [lower]
  have leftLarge : 29 ≤ left := by unfold left length; linarith only [lower]
  have leftPos : 0 < left := (by norm_num : (0 : ℝ) < 29).trans_le leftLarge
  have leftThreshold : 26 ≤ left := (by norm_num : (26 : ℝ) ≤ 29).trans leftLarge
  have widthPos : 0 < width := by unfold width; positivity
  have afterRamp : left + width ≤ upper := by unfold left width upper; linarith only [lengthPos]
  have leftUpper : left ≤ upper := (by linarith only [widthPos] : left ≤ left + width).trans afterRamp
  have shape : ∀ height ∈ Ioc (0 : ℝ) 1,
      OrdConnected ({u | height ≤ commonFrequencyRiseSquare left width u} ∩ Icc left upper) := by
    intro height _
    change OrdConnected (((commonFrequencyRiseSquare left width) ⁻¹' Ici height) ∩ Icc left upper)
    exact ((inferInstance : OrdConnected (Ici height)).preimage_mono
      (commonFrequency_riseSquare_mono left widthPos)).inter inferInstance
  have mass := sprintTailSwitched_logColumn_sub_integral_le leftPos leftUpper
    (commonFrequency_riseSquare_continuous left width) (by norm_num : (0 : ℝ) ≤ 1)
    (sprintTailRadialReciprocalFee_nonneg leftPos.le)
    (fun x _ => (commonFrequency_riseSquare_bounds left width x).1)
    (fun x _ => (commonFrequency_riseSquare_bounds left width x).2) shape
    (fun interior order _ => sprintTailRadial_reciprocalClosed_le leftThreshold interior order)
    (fun order _ => sprintTailRadial_reciprocal_le leftThreshold le_rfl order)
  have integral := commonFrequency_riseSquare_integral_le leftPos widthPos afterRamp
  have rampLoss : 2 * width / (3 * (left + width)) = 2 / 65 := by
    unfold left width
    field_simp [lengthPos.ne']
    ring
  have ratio : upper / left ≤ (29 / 64 * 90 + 1 / 160 + 1 / 5) / (31 / 96 * 90) :=
    (div_le_iff₀ leftPos).mpr (by unfold upper left length; linarith only [lower])
  have expLower := (ordinaryRationalExp_sound (argument := (0.34382 : ℚ)) (scale := 1) (terms := 10)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
  norm_num [ordinaryRationalExp, Finset.sum_range_succ, Nat.factorial] at expLower
  have logCap : log ((29 / 64 * 90 + 1 / 160 + 1 / 5) / (31 / 96 * 90) : ℝ) ≤ 0.34382 :=
    (log_le_iff_le_exp (by norm_num)).mpr (by linarith only [expLower])
  have ratioLog := (log_le_log (div_pos (leftPos.trans_le leftUpper) leftPos) ratio).trans logCap
  refine (commonFrequency_longMass_to_rise lower).trans ?_
  rw [rampLoss] at integral
  simp only [one_mul] at mass
  linarith only [mass, integral, ratioLog, centralSwitched_fee_small leftLarge]

/-- An actual short-column diagonal using the signed harmonic estimate at
the physical left endpoint and the GRH harmonic remainder at the right endpoint. -/
theorem centralSwitched_shortDiagonal_le [GeneralizedRiemannHypothesis] {N : ℕ}
    (lower : 90 ≤ log (N : ℝ))
    (prefixLower : ∀ x : ℝ, 4559 ≤ x →
      -(0.000222 : ℝ) ≤ centralHarmonicPrefix x - log (log x) - meisselMertensConstant)
    (r : ℕ) :
    (∑ p ∈ commonFrequencyShortEnergyPrimes N r,
      ((commonFrequencyShortWindow lower).ramp (log (p : ℝ))) ^ 2 / (p : ℝ)) ≤ 1.33471 := by
  let length := log (N : ℝ)
  let left := (3 / 32) * length - 1 / 80
  let right := (1 - 2 * (31 / 96)) * length
  have leftLower : 8.425 ≤ left := by unfold left length; linarith only [lower]
  have rightLarge : 29 ≤ right := by unfold right length; linarith only [lower]
  have leftPositive : 0 < left := by linarith only [leftLower]
  have order : left ≤ right := by dsimp [left, right, length]; linarith only [lower]
  have leftExp := (ordinaryRationalExp_sound (argument := (8.425 : ℚ)) (scale := 9) (terms := 12)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
  norm_num [ordinaryRationalExp, Finset.sum_range_succ, Nat.factorial] at leftExp
  have leftPrimeRange : (4559 : ℝ) ≤ exp left :=
    (show (4559 : ℝ) ≤ exp 8.425 by linarith only [leftExp]).trans (exp_le_exp.mpr leftLower)
  have rightPrimeRange : (10 ^ 9 : ℝ) ≤ exp right :=
    (log_le_iff_le_exp (by norm_num : (0 : ℝ) < 10 ^ 9)).mp
      ((log_le_log (by norm_num : (0 : ℝ) < 10 ^ 9) (by norm_num : (10 ^ 9 : ℝ) ≤ 10 ^ 11)).trans
        (sprintTailPrimeCount_logOneHundredBillion_le.trans
          ((by norm_num : (26 : ℝ) ≤ 29).trans rightLarge)))
  have rightDefect := (abs_le.mp (centralHarmonicPrefix_abs_defect_exp rightPrimeRange
    (by linarith only [rightLarge]))).2
  have rightMargin : 0.13 * right * exp (-right / 2) ≤ 0.000008 := by
    apply le_trans _ (centralSwitched_fee_small rightLarge)
    unfold sprintTailRadialReciprocalFee
    exact mul_le_mul_of_nonneg_right (by linarith only [rightLarge]) (exp_pos _).le
  have leftDefect := prefixLower (exp left) leftPrimeRange
  simp only [log_exp] at leftDefect
  rw [centralHarmonicPrefix_add_mass (exp_le_exp.mpr order)] at rightDefect
  have ratio : right / left ≤ (31.875 : ℝ) / 8.425 :=
    (div_le_iff₀ leftPositive).mpr (by dsimp [left, right, length]; linarith only [lower])
  have ratioExp := (ordinaryRationalExp_sound (argument := (1.331 : ℚ)) (scale := 2) (terms := 10)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
  norm_num [ordinaryRationalExp, Finset.sum_range_succ, Nat.factorial] at ratioExp
  have ratioLog := (log_le_log (div_pos (leftPositive.trans_le order) leftPositive) ratio).trans
    ((log_le_iff_le_exp (by norm_num : (0 : ℝ) < 31.875 / 8.425)).mpr
      (by linarith only [ratioExp] : 31.875 / 8.425 ≤ exp 1.331))
  rw [log_div (leftPositive.trans_le order).ne' leftPositive.ne'] at ratioLog
  refine (sprintTailSwitched_shortDiagonal_le_primeMass lower r).trans ?_
  change reciprocalPrimeMass (exp left) (exp right) ≤ _
  linarith only [rightDefect, rightMargin, leftDefect, ratioLog]

#print axioms centralSwitched_longDiagonal_le
#print axioms centralSwitched_shortDiagonal_le

end ChenSections.MiddleRevised
