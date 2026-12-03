import SprintCentralSwitchedLongTransport
import SprintCentralSwitchedDiagonals
import SprintCentralAbelLowActualPrice
import SprintTailRadialCompatibility
import RevisedWideShortPrincipalFubini

namespace UnifiedSievePilot

open Finset Real MeasureTheory ChenSections ChenSections.MiddleRevised ChenSections.SectionFour
  ChenSections.LowerRowProof
open private ChenSections.MiddleRevised.centralSwitched_fee_small from SprintCentralSwitchedDiagonals

private theorem centralSwitched_wideShortMass_le [GeneralizedRiemannHypothesis] {length : ℝ}
    (lower : 90 ≤ length)
    (prefixLower : ∀ x : ℝ, 4559 ≤ x →
      -(0.000222 : ℝ) ≤ centralHarmonicPrefix x - log (log x) - meisselMertensConstant) :
    (∑ prime ∈ upperSwitchShortColumnPrimes length, 1 / (prime : ℝ)) ≤ 1.4 := by
  let left := (337 / 3600) * length - 0.0001
  let right := (1 - 2 * (31 / 96)) * length
  have leftLower : 8.4249 ≤ left := by unfold left; linarith only [lower]
  have rightLarge : 29 ≤ right := by unfold right; linarith only [lower]
  have leftPositive : 0 < left := by linarith only [leftLower]
  have order : left ≤ right := by dsimp [left, right]; linarith only [lower]
  have leftExp := (ordinaryRationalExp_sound (argument := (8.4249 : ℚ)) (scale := 9) (terms := 12)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
  norm_num [ordinaryRationalExp, Finset.sum_range_succ, Nat.factorial] at leftExp
  have leftPrimeRange : (4559 : ℝ) ≤ exp left :=
    (show (4559 : ℝ) ≤ exp 8.4249 by linarith only [leftExp]).trans (exp_le_exp.mpr leftLower)
  have rightPrimeRange : (10 ^ 9 : ℝ) ≤ exp right :=
    (log_le_iff_le_exp (by norm_num : (0 : ℝ) < 10 ^ 9)).mp
      ((log_le_log (by norm_num : (0 : ℝ) < 10 ^ 9) (by norm_num : (10 ^ 9 : ℝ) ≤ 10 ^ 11)).trans
        (sprintTailPrimeCount_logOneHundredBillion_le.trans
          ((by norm_num : (26 : ℝ) ≤ 29).trans rightLarge)))
  have rightDefect := (abs_le.mp (centralHarmonicPrefix_abs_defect_exp rightPrimeRange
    (by linarith only [rightLarge]))).2
  have rightMargin : 0.13 * right * exp (-right / 2) ≤ 0.000008 := by
    calc
      _ ≤ sprintTailRadialReciprocalFee right := by
        unfold sprintTailRadialReciprocalFee
        exact mul_le_mul_of_nonneg_right (by linarith only [rightLarge]) (exp_pos _).le
      _ ≤ _ := ChenSections.MiddleRevised.centralSwitched_fee_small rightLarge
  have leftDefect := prefixLower (exp left) leftPrimeRange
  simp only [log_exp] at leftDefect
  rw [centralHarmonicPrefix_add_mass (exp_le_exp.mpr order)] at rightDefect
  have ratio : right / left ≤ 3.8 :=
    (div_le_iff₀ leftPositive).mpr (by dsimp [left,right]; linarith only [lower])
  have ratioExp := (ordinaryRationalExp_sound (argument := (1.35 : ℚ)) (scale := 2) (terms := 9)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
  norm_num [ordinaryRationalExp, Finset.sum_range_succ, Nat.factorial] at ratioExp
  have ratioLog := (log_le_log (div_pos (leftPositive.trans_le order) leftPositive) ratio).trans
    ((log_le_iff_le_exp (by norm_num : (0 : ℝ) < 3.8)).mpr
      (by linarith only [ratioExp] : 3.8 ≤ exp 1.35))
  rw [log_div (leftPositive.trans_le order).ne' leftPositive.ne'] at ratioLog
  have massUpper : reciprocalPrimeMass (exp left) (exp right) ≤ 1.4 := by
    linarith only [rightDefect, rightMargin, leftDefect, ratioLog]
  refine le_trans ?_ massUpper
  unfold reciprocalPrimeMass
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
  intro prime member
  simp only [upperSwitchShortColumnPrimes, mem_filter, mem_Icc, Nat.ceil_le] at member
  have below : left < (337 / 3600) * length := by unfold left; linarith
  exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(Nat.floor_lt (exp_pos _).le).mpr
    ((exp_lt_exp.mpr below).trans_le member.1.1), member.1.2⟩, member.2⟩

/-- All long replacements are paid by the exact Schoenfeld fee. The only
remaining radial premise is the uniform weighted closed short-column estimate. -/
theorem centralSwitched_rawWide_le_of_shortColumn [GeneralizedRiemannHypothesis] {length : ℝ}
    (lower : 90 ≤ length)
    (prefixLower : ∀ x : ℝ, 4559 ≤ x →
      -(0.000222 : ℝ) ≤ centralHarmonicPrefix x - log (log x) - meisselMertensConstant)
    (short : ∀ radius ≤ 1, ∀ gate ∈ Set.Icc (31 / 96 : ℝ) (65 / 192),
      length * upperClosedShortDiagonalError length radius gate ≤ 0.018033) :
    sprintTailSwitchedRawWide length ≤ (0.27629 - 1.345 / length) + centralSwitchedLongRawFee length := by
  rw [sprintTailSwitchedRawWide_eq_historical]
  have tailShort := upperSwitch_shortReplacement_of_closedDiagonalError lower short
  have radial := upperSwitchRadial_integral_bound lower
  have lengthPositive : 0 < length := by linarith only [lower]
  have saved : (0 : ℝ) ≤ 0.000217 / length := by positivity
  calc
    _ ≤ upperSwitchWideContinuousPrimePrincipal length + centralSwitchedLongRawFee length :=
      centralSwitched_wideRampedPrincipal_le lower (centralSwitched_wideShortMass_le lower prefixLower)
    _ ≤ ((6 * (∫ v in Set.Ioi (0 : ℝ), quarticRadialDensity length v *
        upperSwitchRadialB (1 - v / length)) + 0.018033 / length)) + centralSwitchedLongRawFee length :=
      add_le_add tailShort le_rfl
    _ ≤ ((0.276287 - 1.36325 / length) + 0.018033 / length) + centralSwitchedLongRawFee length :=
      add_le_add (add_le_add radial le_rfl) le_rfl
    _ ≤ _ := by
      simp only [div_eq_mul_inv] at saved ⊢
      linarith only [saved]

theorem centralSwitched_rawWide_le_of_actual_shortColumn [GeneralizedRiemannHypothesis]
    {length : ℝ} (lower : 90 ≤ length)
    (short : ∀ radius ≤ 1, ∀ gate ∈ Set.Icc (31 / 96 : ℝ) (65 / 192),
      length * upperClosedShortDiagonalError length radius gate ≤ 0.018033) :
    sprintTailSwitchedRawWide length ≤ (0.27629 - 1.345 / length) + centralSwitchedLongRawFee length :=
  centralSwitched_rawWide_le_of_shortColumn lower (fun _ from4559 =>
    centralHarmonicPrefix_low_defect_ge from4559) short

#print axioms centralSwitched_rawWide_le_of_actual_shortColumn

end UnifiedSievePilot
