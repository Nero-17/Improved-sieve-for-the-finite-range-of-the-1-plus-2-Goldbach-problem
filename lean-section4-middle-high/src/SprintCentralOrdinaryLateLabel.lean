import SprintCentralOrdinaryLateLabelFinite
import SprintCentralOrdinaryLateMertens
import SprintCentralOrdinaryEulerVolume
import SprintTailDistributionLabelLarge

namespace UnifiedSievePilot

open Finset Real ChenSections ChenSections.MiddleRevised UpperProduct

open private centralOrdinary_markedVolume_preserveTwin from SprintCentralOrdinaryEulerVolume

noncomputable section

private theorem centralOrdinaryLateLabel_error_le {length : ℝ} (large : 110 ≤ length) :
    upperSwitchEulerError length ≤ 0.001119 := by
  have base : (165 / 16 : ℝ) ≤ (3 / 32) * length := by linarith only [large]
  have anchor : (173.4 : ℝ) ≤ exp (165 / 32) := by
    have certified := (ordinaryRationalExp_sound (argument := (165 / 32 : ℚ)) (scale := 6) (terms := 12)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
    norm_num [ordinaryRationalExp, Finset.sum_range_succ, Nat.factorial] at certified
    linarith only [certified]
  have exponential : (173.4 : ℝ) ≤ exp (((3 / 32) * length) / 2) :=
    anchor.trans (exp_le_exp.mpr (by linarith only [base]))
  unfold upperSwitchEulerError
  apply max_le _ (by norm_num)
  rw [show -((3 / 32 : ℝ) * length) / 2 = -(((3 / 32) * length) / 2) by ring,
    exp_neg, ← div_eq_mul_inv, div_div]
  exact (div_le_div_of_nonneg_left (by norm_num) (by norm_num : (0 : ℝ) < 173.4 * (165 / 16))
    (mul_le_mul exponential base (by norm_num) (exp_pos _).le)).trans (by norm_num)

private theorem centralOrdinaryLateLabel_length_of_prime {length : ℝ} {prime : ℕ}
    (large : 31622 ≤ prime) (inside : (prime : ℝ) ≤ exp ((3 / 32) * length)) :
    110 ≤ length := by
  have ceiling : exp (165 / 16 : ℝ) < 31622 := by
    have certified := (ordinaryRationalExp_sound (argument := (165 / 16 : ℚ)) (scale := 11) (terms := 12)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2
    norm_num [ordinaryRationalExp, Finset.sum_range_succ, Nat.factorial] at certified
    linarith only [certified]
  have realLarge : (31622 : ℝ) ≤ prime := by exact_mod_cast large
  have comparison := (exp_lt_exp.mp (ceiling.trans_le (realLarge.trans inside))).le
  linarith only [comparison]

/-- Exact physical logarithmic label on the later central interval,
using a directed finite prefix followed by the signed Mertens tail. -/
theorem centralOrdinaryLabel_late [GeneralizedRiemannHypothesis] {N prime : ℕ}
    (lower : 108 ≤ log (N : ℝ)) (primeLower : 13 ≤ prime)
    (inside : (prime : ℝ) ≤ exp ((3 / 32) * log (N : ℝ)))
    (sample : ℕ → ℝ) (drawLower : 0 ≤ sample prime) (drawUpper : sample prime ≤ 1) :
    (0.998529 : ℝ) * log (prime : ℝ) ≤ ordinaryPhysicalLabel (log (N : ℝ)) sample prime := by
  let length := log (N : ℝ)
  have basePos : 0 < (3 / 32 : ℝ) * length := by dsimp only [length]; linarith only [lower]
  apply sprintTail_label_ge_log_of_volume_ratio sample (by omega) (by norm_num) drawLower drawUpper
  by_cases finite : prime ≤ 31622
  · have numerator := (div_le_iff₀ basePos).mp (centralOrdinary_markedVolume_ge_7403 lower)
    have denominator := centralOrdinaryLateLabel_finite primeLower finite
    have scaled := mul_le_mul_of_nonneg_left denominator (by norm_num : (0 : ℝ) ≤ 0.998529)
    nlinarith only [numerator, scaled]
  have primeLarge : 31622 ≤ prime := (lt_of_not_ge finite).le
  have primeReal : (31622 : ℝ) ≤ prime := by exact_mod_cast primeLarge
  have lengthLarge := centralOrdinaryLateLabel_length_of_prime primeLarge inside
  have eulerError := centralOrdinaryLateLabel_error_le lengthLarge
  have productPositive : 0 < infiniteTwinProduct := Manuscript.oddPrime_product_pos
  have finiteRatio := twinProduct_ratio (prime : ℝ) (by linarith only [primeReal])
  have finiteNonnegative : 0 ≤ finiteTwinProduct (prime : ℝ) :=
    productPositive.le.trans ((one_le_div productPositive).mp finiteRatio.1)
  have tailTwin : finiteTwinProduct (prime : ℝ) ≤ (1.000032 : ℝ) * infiniteTwinProduct := by
    refine ((div_le_iff₀ productPositive).mp finiteRatio.2).trans
      (mul_le_mul_of_nonneg_right ?_ productPositive.le)
    have inverse : 1 / ((prime : ℝ) - 2) ≤ 0.000032 := by
      apply (div_le_iff₀ (by linarith only [primeReal] : 0 < (prime : ℝ) - 2)).mpr
      linarith only [primeReal]
    linarith only [inverse]
  have exponential : exp (0.000317 : ℝ) ≤ 1.000318 := by
    have certified := ordinaryRationalExp_sound (argument := 0.000317) (scale := 1) (terms := 7)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    exact certified.2.trans (Rat.cast_le.mpr (by decide +kernel))
  have productNN : 0 ≤ exp (-eulerMascheroniConstant) * infiniteTwinProduct :=
    mul_nonneg (exp_pos _).le productPositive.le
  have before := centralOrdinary_mertens_primeProduct_times_log_upper primeLarge
  have actual := centralOrdinary_markedVolume_preserveTwin (N := N) (by linarith only [lower])
  rw [tail_oddPrime_volumeBefore_eq_mertensTwin (by linarith only [primeReal])]
  calc
    _ = (0.998529 * 2) * ((log (prime : ℝ) * ∏ p ∈ primesBelow (prime : ℝ), mertensFactor p) *
          finiteTwinProduct (prime : ℝ)) := by ring
    _ ≤ (0.998529 * 2) * ((exp (-eulerMascheroniConstant) * exp 0.000317) * (1.000032 * infiniteTwinProduct)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul before tailTwin finiteNonnegative (by positivity)) (by norm_num)
    _ ≤ (0.998529 * 2 * 1.000318 * 1.000032) * (exp (-eulerMascheroniConstant) * infiniteTwinProduct) := by
      have cap := mul_le_mul_of_nonneg_left exponential
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 0.998529 * 2 * 1.000032) productNN)
      convert cap using 1 <;> ring
    _ ≤ 2 * exp (-eulerMascheroniConstant) * infiniteTwinProduct * (1 - 0.001119) := by
      convert mul_le_mul_of_nonneg_right (show (0.998529 * 2 * 1.000318 * 1.000032 : ℝ) ≤
        2 * (1 - 0.001119) by norm_num) productNN using 1 <;> ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left (sub_le_sub_left eulerError 1)
      (mul_nonneg (by positivity) productPositive.le)).trans actual

#print axioms centralOrdinaryLabel_late

end
end UnifiedSievePilot
