import Mathlib.Analysis.Complex.ExponentialBounds
import SwitchedSpectralTable

namespace UnifiedSievePilot

open Finset Real
open scoped BigOperators

private def positiveTaylor (x : ℚ) : ℚ :=
  ∑ n ∈ range 16, x ^ n / (n.factorial : ℚ)

private theorem positiveTaylor_le_exp {x : ℚ} (nonnegative : 0 ≤ x) :
    (positiveTaylor x : ℝ) ≤ exp (x : ℝ) := by
  have realNonnegative : 0 ≤ (x : ℝ) := by exact_mod_cast nonnegative
  unfold positiveTaylor
  push_cast
  exact Real.sum_le_exp_of_nonneg realNonnegative 16

set_option maxHeartbeats 1000000 in
private theorem positiveTaylor_pos {x : ℚ} (nonnegative : 0 ≤ x) : 0 < (positiveTaylor x : ℝ) := by
  have realNonnegative : 0 ≤ (x : ℝ) := by exact_mod_cast nonnegative
  let term (n : ℕ) := (x : ℝ) ^ n / (n.factorial : ℝ)
  have termsNonnegative (n : ℕ) : 0 ≤ term n :=
    div_nonneg (pow_nonneg realNonnegative n) (by positivity)
  have bound : term 0 ≤ ∑ n ∈ range 16, term n :=
    Finset.single_le_sum (fun n _ => termsNonnegative n) (show (0 : ℕ) ∈ range 16 by decide)
  have firstTerm : term 0 = 1 := by simp [term]
  rw [firstTerm] at bound
  unfold positiveTaylor
  push_cast
  exact zero_lt_one.trans_le bound

private theorem log_le_of_taylor {base x : ℚ} (basePos : 0 < base)
    (nonnegative : 0 ≤ x) (checked : base ≤ positiveTaylor x) : log (base : ℝ) ≤ (x : ℝ) := by
  rw [Real.log_le_iff_le_exp (by exact_mod_cast basePos)]
  exact (Rat.cast_le.mpr checked).trans (positiveTaylor_le_exp nonnegative)

set_option maxRecDepth 12000 in
private theorem log_four72_le : log (4.72 : ℝ) ≤ 1.552 := by
  have checked := log_le_of_taylor (base := 4.72) (x := 1.552) (by norm_num) (by norm_num)
    (by decide +kernel)
  norm_num at checked ⊢
  exact checked

set_option maxRecDepth 12000 in
private theorem log_two_le : log (2 : ℝ) ≤ 0.693148 := by
  have checked := log_le_of_taylor (base := 2) (x := 0.693148) (by norm_num) (by norm_num)
    (by decide +kernel)
  norm_num at checked ⊢
  exact checked

/-- The Chernoff parameter is chosen from the dyadic bucket coordinate. -/
def switchedSpectralK (bucket : ℕ) : ℚ := 4 / (18 + (17 / 50) * bucket)

private def exponentCap (bucket : ℕ) (slope intercept boundMass boundCharge : ℚ) : ℚ :=
  let k := switchedSpectralK bucket
  3 * k * 1.552 + k * (3 * intercept / slope + boundCharge / boundMass + (3 * k) / (1 - 3 * k)) +
    (4 * k) * ((bucket : ℚ) / 8 * 0.693148) - 4

private def checkedFourthWidth (bucket ticks : ℕ) (slope intercept boundMass boundCharge : ℚ) : Prop :=
  let k := switchedSpectralK bucket
  let exponent := exponentCap bucket slope intercept boundMass boundCharge
  exponent ≤ 0 ∧ 0 < k ∧ 3 * k < 1 ∧
    slope ^ 3 * boundMass / ((k ^ 4 * (1 - 3 * k)) * positiveTaylor (-exponent)) ≤
      (ticks : ℚ) / 10 ^ 12

private instance (bucket ticks : ℕ) (slope intercept boundMass boundCharge : ℚ) :
    Decidable (checkedFourthWidth bucket ticks slope intercept boundMass boundCharge) := by
  unfold checkedFourthWidth
  infer_instance

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem switchedFourthWidths_checked : switchedSpectralTable.all (fun row => decide (
    checkedFourthWidth row.bucket row.firstFourth 0.3777653749963 0.460043649610 0.1731634510832 0.773052569135 ∧
    checkedFourthWidth row.bucket row.secondFourth 0.1776546691198 0.252237923025 0.1420164203581 0.548757250569)) = true := by
  simp only [switchedSpectralTable, List.all_append, Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

/-- The scalar charged under the radical after the common Mellin mass
has been factored out of the old Poisson fourth-moment upper bound. -/
noncomputable def switchedSpectralFourth (k conductorLog slope intercept boundMass boundCharge : ℝ) : ℝ :=
  slope ^ 3 * boundMass * exp (3 * k * log 4.72 +
    k * (3 * intercept / slope + boundCharge / boundMass + (3 * k) / (1 - 3 * k)) +
    (4 * k) * conductorLog - 4) / (k ^ 4 * (1 - 3 * k))

set_option maxHeartbeats 1000000 in
private theorem switchedSpectralFourth_le_tick {bucket ticks : ℕ}
    {slope intercept boundMass boundCharge : ℚ} {ell : ℝ}
    (slopePositive : 0 < slope) (massPositive : 0 < boundMass)
    (conductorLog : ell ≤ (bucket : ℝ) / 8 * log 2)
    (checked : checkedFourthWidth bucket ticks slope intercept boundMass boundCharge) :
    switchedSpectralFourth (switchedSpectralK bucket : ℝ) ell slope intercept boundMass boundCharge ≤
      (ticks : ℝ) / 10 ^ 12 := by
  obtain ⟨negative, kPositive, kUpper, algebraic⟩ := checked
  let k : ℝ := switchedSpectralK bucket
  let exponent : ℝ := exponentCap bucket slope intercept boundMass boundCharge
  have kRealPositive : 0 < k := Rat.cast_pos.mpr kPositive
  have kRealUpper : 3 * k < 1 := by dsimp [k]; exact_mod_cast kUpper
  have kDenominator : 0 < k ^ 4 * (1 - 3 * k) := mul_pos (pow_pos kRealPositive _) (sub_pos.mpr kRealUpper)
  have numerator : 0 ≤ (slope : ℝ) ^ 3 * (boundMass : ℝ) := by positivity
  have ellUpper : ell ≤ (bucket : ℝ) / 8 * 0.693148 := conductorLog.trans
    (mul_le_mul_of_nonneg_left log_two_le (by positivity))
  have exponentBound : 3 * k * log 4.72 +
      k * (3 * (intercept : ℝ) / slope + (boundCharge : ℝ) / boundMass + (3 * k) / (1 - 3 * k)) +
      (4 * k) * ell - 4 ≤ exponent := by
    dsimp [exponent, exponentCap]
    push_cast
    change 3 * k * log 4.72 + _ + (4 * k) * ell - 4 ≤ 3 * k * 1.552 + _ + (4 * k) * _ - 4
    have head := mul_le_mul_of_nonneg_left log_four72_le (by positivity : 0 ≤ 3 * k)
    have tail := mul_le_mul_of_nonneg_left ellUpper (by positivity : 0 ≤ 4 * k)
    linarith
  have taylorBound := positiveTaylor_le_exp (x := -exponentCap bucket slope intercept boundMass boundCharge)
    (neg_nonneg.mpr negative)
  have taylorPositive : 0 < (positiveTaylor (-exponentCap bucket slope intercept boundMass boundCharge) : ℝ) :=
    positiveTaylor_pos (neg_nonneg.mpr negative)
  have inverseBound : exp exponent ≤
      1 / (positiveTaylor (-exponentCap bucket slope intercept boundMass boundCharge) : ℝ) := by
    push_cast at taylorBound
    rw [Real.exp_neg] at taylorBound
    exact (le_div_iff₀ taylorPositive).mpr (by
      have h := mul_le_mul_of_nonneg_left taylorBound (Real.exp_pos exponent).le
      change exp exponent * ↑(positiveTaylor (-exponentCap bucket slope intercept boundMass boundCharge)) ≤ 1
      exact h.trans_eq (mul_inv_cancel₀ (Real.exp_pos exponent).ne'))
  change (slope : ℝ) ^ 3 * (boundMass : ℝ) * exp _ / (k ^ 4 * (1 - 3 * k)) ≤ _
  calc
    _ ≤ (slope : ℝ) ^ 3 * (boundMass : ℝ) *
        (1 / (positiveTaylor (-exponentCap bucket slope intercept boundMass boundCharge) : ℝ)) /
        (k ^ 4 * (1 - 3 * k)) :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left ((Real.exp_le_exp.mpr exponentBound).trans inverseBound) numerator)
        kDenominator.le
    _ = (slope : ℝ) ^ 3 * (boundMass : ℝ) /
        ((k ^ 4 * (1 - 3 * k)) * (positiveTaylor (-exponentCap bucket slope intercept boundMass boundCharge) : ℝ)) := by
      field_simp [kDenominator.ne', taylorPositive.ne']
      <;> ring
    _ ≤ _ := by
      have realBound := (Rat.cast_le (K := ℝ)).mpr algebraic
      push_cast at realBound
      exact realBound

theorem switchedSpectralFourthRowCap {row : SwitchedSpectralRow} (member : row ∈ switchedSpectralTable)
    {ell : ℝ} (conductorLog : ell ≤ (row.bucket : ℝ) / 8 * log 2) :
    switchedSpectralFourth (switchedSpectralK row.bucket : ℝ) ell 0.3777653749963 0.460043649610
      0.1731634510832 0.773052569135 ≤ (row.firstFourth : ℝ) / 10 ^ 12 ∧
    switchedSpectralFourth (switchedSpectralK row.bucket : ℝ) ell 0.1776546691198 0.252237923025
      0.1420164203581 0.548757250569 ≤ (row.secondFourth : ℝ) / 10 ^ 12 := by
  obtain ⟨first, second⟩ := of_decide_eq_true (List.all_eq_true.mp switchedFourthWidths_checked row member)
  have firstBound := switchedSpectralFourth_le_tick (by norm_num) (by norm_num) conductorLog first
  have secondBound := switchedSpectralFourth_le_tick (by norm_num) (by norm_num) conductorLog second
  norm_num at firstBound secondBound ⊢
  exact ⟨firstBound, secondBound⟩

#print axioms switchedSpectralFourthRowCap

end UnifiedSievePilot
