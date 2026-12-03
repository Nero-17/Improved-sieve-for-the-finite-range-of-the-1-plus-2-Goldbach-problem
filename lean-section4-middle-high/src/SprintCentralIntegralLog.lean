import SprintCentralIntegralCell
import OrdinaryDirectedLog
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

namespace UnifiedSievePilot.SprintCentralIntegral

open MeasureTheory Set

noncomputable section

/-- Directed cubic upper approximation to the logarithm of a positive cell ratio. -/
theorem log_one_add_le_cubic {ratio : ℝ} (nonnegative : 0 ≤ ratio) :
    Real.log (1 + ratio) ≤ ratio - ratio ^ 2 / 2 + ratio ^ 3 / 3 := by
  have denominatorAway : ∀ x ∈ uIcc (0 : ℝ) ratio, (1 : ℝ) + x ≠ 0 := by
    intro x member
    rw [uIcc_of_le nonnegative] at member
    linarith [member.1]
  have integrable : IntervalIntegrable (fun x : ℝ => 1 / (1 + x)) volume 0 ratio :=
    (continuousOn_const.div (continuous_const.add continuous_id).continuousOn denominatorAway).intervalIntegrable
  have logValue : (∫ x in (0 : ℝ)..ratio, 1 / (1 + x)) = Real.log (1 + ratio) := by
    have derivative (x : ℝ) (member : x ∈ uIcc (0 : ℝ) ratio) :
        HasDerivAt (fun x : ℝ => Real.log (1 + x)) (1 / (1 + x)) x := by
      simpa only [add_comm x, one_div, id_eq] using
        (((hasDerivAt_id' x).const_add (1 : ℝ)).log
          (by simpa only [add_comm] using denominatorAway x member))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt derivative integrable]
    simp
  have polynomial : Continuous (fun x : ℝ => 1 - x + x ^ 2) := by fun_prop
  have polynomialValue : (∫ x in (0 : ℝ)..ratio, 1 - x + x ^ 2) =
      ratio - ratio ^ 2 / 2 + ratio ^ 3 / 3 := by
    have derivative (x : ℝ) :
        HasDerivAt (fun x : ℝ => x - x ^ 2 / 2 + x ^ 3 / 3) (1 - x + x ^ 2) x := by
      have identity := hasDerivAt_id' x
      convert ((identity.sub ((identity.pow 2).div_const 2)).add
        ((identity.pow 3).div_const 3)) using 1 <;> ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => derivative x) (polynomial.intervalIntegrable _ _)]
    ring
  rw [← logValue, ← polynomialValue]
  apply intervalIntegral.integral_mono_on nonnegative integrable (polynomial.intervalIntegrable _ _)
  intro x member
  apply (div_le_iff₀ (by linarith [member.1] : 0 < 1 + x)).mpr
  nlinarith only [pow_nonneg member.1 3]

theorem halfReciprocalCell_le {left right : ℝ} (leftPositive : 0 < left)
    (ordered : left ≤ right) :
    (1 / 2 : ℝ) * (∫ x in left..right, x⁻¹) ≤
      (1 / 2 : ℝ) * ((right - left) / left - ((right - left) / left) ^ 2 / 2 +
        ((right - left) / left) ^ 3 / 3) := by
  have away : (0 : ℝ) ∉ uIcc left right := by
    rw [uIcc_of_le ordered]
    exact fun member => (not_le_of_gt leftPositive) member.1
  rw [integral_inv away, show right / left = 1 + (right - left) / left by
    field_simp [leftPositive.ne'] <;> ring]
  exact mul_le_mul_of_nonneg_left
    (log_one_add_le_cubic (div_nonneg (sub_nonneg.mpr ordered) leftPositive.le)) (by norm_num)

/-- The fixed singleton and baseline term after the exact exterior integration. -/
def exteriorSingleton : ℝ :=
  (Real.log (31 / 15) + (45 / 76) * Real.log (945 / 527)) / 2

set_option maxHeartbeats 2000000 in
theorem exteriorSingleton_le : exteriorSingleton ≤ 0.53585861388132 := by
  have first := (ordinaryRationalLogStep_sound
    (by decide : 0 < (15 : ℕ)) (by decide : 15 ≤ (31 : ℕ)) 20).2
  have second := (ordinaryRationalLogStep_sound
    (by decide : 0 < (527 : ℕ)) (by decide : 527 ≤ (945 : ℕ)) 20).2
  have rational :
      (((ordinaryRationalLogStep 31 15 20).2 +
        (45 / 76 : ℚ) * (ordinaryRationalLogStep 945 527 20).2) / 2 : ℚ) ≤
        53585861388132 / 100000000000000 := by
    norm_num [ordinaryRationalLogStep, Finset.sum_range_succ]
  have realRational :
      (((ordinaryRationalLogStep 31 15 20).2 : ℝ) +
        (45 / 76) * ((ordinaryRationalLogStep 945 527 20).2 : ℝ)) / 2 ≤
        0.53585861388132 := by
    have casted : ((((ordinaryRationalLogStep 31 15 20).2 +
        (45 / 76 : ℚ) * (ordinaryRationalLogStep 945 527 20).2) / 2 : ℚ) : ℝ) ≤
        ((53585861388132 / 100000000000000 : ℚ) : ℝ) := by exact_mod_cast rational
    push_cast at casted
    simpa only [show (53585861388132 / 100000000000000 : ℝ) = 0.53585861388132 by norm_num] using casted
  have firstReal : Real.log (31 / 15) ≤ ((ordinaryRationalLogStep 31 15 20).2 : ℝ) := by
    norm_num only [Nat.cast_ofNat] at first
    exact first
  have secondReal : Real.log (945 / 527) ≤ ((ordinaryRationalLogStep 945 527 20).2 : ℝ) := by
    norm_num only [Nat.cast_ofNat] at second
    exact second
  unfold exteriorSingleton
  exact (div_le_div_of_nonneg_right
    (add_le_add firstReal (mul_le_mul_of_nonneg_left secondReal (by norm_num))) (by norm_num)).trans
    realRational

#print axioms halfReciprocalCell_le
#print axioms exteriorSingleton_le

end

end UnifiedSievePilot.SprintCentralIntegral
