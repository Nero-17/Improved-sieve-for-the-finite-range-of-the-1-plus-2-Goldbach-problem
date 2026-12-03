import SprintCentralIntegralExtra
import SprintCentralIntegralLog

namespace UnifiedSievePilot.SprintCentralIntegral

open MeasureTheory Set

noncomputable section

def markedCapacity (cutoff mark : ℝ) : ℝ :=
  (19 / 40 - mark) / ((3 / 32) * cutoff)

def singletonIntegrand (cutoff mark : ℝ) : ℝ :=
  (1 + singletonMass (markedCapacity cutoff mark) (1 / cutoff) / cutoff) / (2 * mark)

private theorem singletonIntegrand_before {cutoff mark : ℝ} (cutoffPositive : 0 < cutoff)
    (markUpper : mark ≤ 31 / 160) :
    singletonIntegrand cutoff mark = mark⁻¹ / 2 := by
  have accepted : (1 : ℝ) / cutoff ≤ markedCapacity cutoff mark / 3 := by
    unfold markedCapacity
    rw [div_div, div_le_div_iff₀ cutoffPositive (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right markUpper cutoffPositive.le]
  unfold singletonIntegrand singletonMass continuationEnd
  rw [min_eq_left (le_max_of_le_right accepted), sub_self, zero_div, add_zero]
  rw [← one_div mark, div_div, mul_comm mark 2]

private theorem singletonIntegrand_after {cutoff mark : ℝ} (cutoffPositive : 0 < cutoff)
    (cutoffUpper : cutoff ≤ 7 / 25) (markLower : 31 / 160 ≤ mark)
    (markUpper : mark ≤ 21 / 80) :
    singletonIntegrand cutoff mark = (9 / 32 : ℝ) / (2 * mark * (19 / 40 - mark)) := by
  have markPositive : 0 < mark := by linarith
  have residualPositive : 0 < (19 / 40 : ℝ) - mark := by linarith
  have continued : (1 : ℝ) ≤ markedCapacity cutoff mark / 3 := by
    unfold markedCapacity
    rw [div_div, le_div_iff₀ (by positivity)]
    linarith
  have rejected : markedCapacity cutoff mark / 3 ≤ (1 : ℝ) / cutoff := by
    unfold markedCapacity
    rw [div_div, div_le_div_iff₀ (by positivity) cutoffPositive]
    nlinarith only [mul_le_mul_of_nonneg_right markLower cutoffPositive.le]
  unfold singletonIntegrand singletonMass continuationEnd
  rw [max_eq_right continued, min_eq_right rejected]
  unfold markedCapacity
  field_simp [cutoffPositive.ne', markPositive.ne', residualPositive.ne']
  <;> ring

private theorem singleton_right_point_bounds {mark : ℝ}
    (member : mark ∈ uIcc (31 / 160 : ℝ) (21 / 80 : ℝ)) :
    0 < mark ∧ 0 < (19 / 40 : ℝ) - mark := by
  rw [uIcc_of_le (by norm_num : (31 / 160 : ℝ) ≤ 21 / 80)] at member
  constructor <;> linarith [member.1, member.2]

private theorem singleton_right_continuousOn :
    ContinuousOn (fun mark : ℝ => (9 / 32 : ℝ) / (2 * mark * (19 / 40 - mark)))
      (uIcc (31 / 160 : ℝ) (21 / 80 : ℝ)) := by
  have denominatorContinuous : Continuous (fun mark : ℝ => 2 * mark * (19 / 40 - mark)) :=
    (continuous_const.mul continuous_id).mul (continuous_const.sub continuous_id)
  refine continuousOn_const.div denominatorContinuous.continuousOn ?_
  intro mark member
  obtain ⟨markPositive, residualPositive⟩ := singleton_right_point_bounds member
  have twoPositive : (0 : ℝ) < 2 := by norm_num
  exact (mul_pos (mul_pos twoPositive markPositive) residualPositive).ne'

private theorem singleton_integral_right :
    (∫ mark in (31 / 160 : ℝ)..(21 / 80 : ℝ), (9 / 32 : ℝ) / (2 * mark * (19 / 40 - mark))) =
      (45 / 152 : ℝ) * Real.log (945 / 527) := by
  have markAway : (0 : ℝ) ∉ uIcc (31 / 160 : ℝ) (21 / 80 : ℝ) := by
    intro member
    exact (lt_irrefl (0 : ℝ)) (singleton_right_point_bounds member).1
  have reflectedAway : (0 : ℝ) ∉ uIcc (19 / 40 - 21 / 80 : ℝ) (19 / 40 - 31 / 160 : ℝ) := by
    rw [uIcc_of_le (by norm_num)]
    norm_num
  have marksIntegrable : IntervalIntegrable (fun mark : ℝ => mark⁻¹) volume (31 / 160) (21 / 80) :=
    (continuousOn_id.inv₀ (fun _ member => (singleton_right_point_bounds member).1.ne')).intervalIntegrable
  have residualContinuous : Continuous (fun mark : ℝ => 19 / 40 - mark) :=
    continuous_const.sub continuous_id
  have residualIntegrable :
      IntervalIntegrable (fun mark : ℝ => (19 / 40 - mark)⁻¹) volume (31 / 160) (21 / 80) :=
    (residualContinuous.continuousOn.inv₀
      (fun _ member => (singleton_right_point_bounds member).2.ne')).intervalIntegrable
  have partialFraction :
      (∫ mark in (31 / 160 : ℝ)..(21 / 80 : ℝ), (9 / 32 : ℝ) / (2 * mark * (19 / 40 - mark))) =
        ∫ mark in (31 / 160 : ℝ)..(21 / 80 : ℝ), (45 / 152 : ℝ) * (mark⁻¹ + (19 / 40 - mark)⁻¹) := by
    apply intervalIntegral.integral_congr
    intro mark member
    obtain ⟨markPositive, residualPositive⟩ := singleton_right_point_bounds member
    have scaledResidual : (19 : ℝ) - mark * 40 ≠ 0 := by linarith only [residualPositive]
    field_simp [markPositive.ne', residualPositive.ne', scaledResidual]
    <;> ring
  rw [partialFraction, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add marksIntegrable residualIntegrable, integral_inv markAway,
    intervalIntegral.integral_comp_sub_left (fun mark : ℝ => mark⁻¹) (19 / 40),
    integral_inv reflectedAway, ← Real.log_mul (by norm_num) (by norm_num)]
  norm_num

set_option maxHeartbeats 1000000 in
theorem singletonIntegral_eq {cutoff : ℝ} (cutoffPositive : 0 < cutoff)
    (cutoffUpper : cutoff ≤ 7 / 25) :
    (∫ mark in (3 / 32 : ℝ)..(21 / 80 : ℝ), singletonIntegrand cutoff mark) =
      exteriorSingleton := by
  have leftOrdered : (3 / 32 : ℝ) ≤ 31 / 160 := by norm_num
  have rightOrdered : (31 / 160 : ℝ) ≤ 21 / 80 := by norm_num
  have firstEq (mark : ℝ) (member : mark ∈ uIcc (3 / 32 : ℝ) (31 / 160 : ℝ)) :
      singletonIntegrand cutoff mark = mark⁻¹ / 2 := by
    rw [uIcc_of_le leftOrdered] at member
    exact singletonIntegrand_before cutoffPositive member.2
  have secondEq (mark : ℝ) (member : mark ∈ uIcc (31 / 160 : ℝ) (21 / 80 : ℝ)) :
      singletonIntegrand cutoff mark = (9 / 32 : ℝ) / (2 * mark * (19 / 40 - mark)) := by
    rw [uIcc_of_le rightOrdered] at member
    exact singletonIntegrand_after cutoffPositive cutoffUpper member.1 member.2
  have leftAway : (0 : ℝ) ∉ uIcc (3 / 32 : ℝ) (31 / 160 : ℝ) := by
    rw [uIcc_of_le leftOrdered]
    intro member
    norm_num at member
  have leftContinuous : ContinuousOn (fun mark : ℝ => mark⁻¹ / 2) (uIcc (3 / 32 : ℝ) (31 / 160 : ℝ)) :=
    (continuousOn_id.inv₀ (fun _ member => ne_of_mem_of_not_mem member leftAway)).div
      continuousOn_const (by norm_num)
  have leftIntegrable : IntervalIntegrable (singletonIntegrand cutoff) volume (3 / 32) (31 / 160) :=
    (leftContinuous.congr firstEq).intervalIntegrable
  have rightIntegrable : IntervalIntegrable (singletonIntegrand cutoff) volume (31 / 160) (21 / 80) :=
    (singleton_right_continuousOn.congr secondEq).intervalIntegrable
  rw [← intervalIntegral.integral_add_adjacent_intervals leftIntegrable rightIntegrable,
    intervalIntegral.integral_congr firstEq, intervalIntegral.integral_congr secondEq,
    intervalIntegral.integral_div, integral_inv leftAway, singleton_integral_right, exteriorSingleton]
  rw [show ((31 / 160 : ℝ) / (3 / 32)) = 31 / 15 by norm_num]
  ring

/-- A single exterior capacity cell, with directed integration in its positive mark. -/
theorem exteriorExtraCell_le {left right bound : ℝ} (leftPositive : 0 < left)
    (ordered : left ≤ right) (boundNonnegative : 0 ≤ bound) (extra : ℝ → ℝ)
    (integrable : IntervalIntegrable (fun mark => extra mark / mark) volume left right)
    (bounded : ∀ mark ∈ Icc left right, extra mark ≤ bound) :
    (1 / 2 : ℝ) * (∫ mark in left..right, extra mark / mark) ≤
      bound * (1 / 2) * ((right - left) / left - ((right - left) / left) ^ 2 / 2 +
        ((right - left) / left) ^ 3 / 3) := by
  have away : (0 : ℝ) ∉ uIcc left right := by
    rw [uIcc_of_le ordered]
    exact fun member => (not_le_of_gt leftPositive) member.1
  have reciprocal : IntervalIntegrable (fun mark : ℝ => mark⁻¹) volume left right :=
    (continuousOn_id.inv₀ (fun _ member => ne_of_mem_of_not_mem member away)).intervalIntegrable
  have comparison : (∫ mark in left..right, extra mark / mark) ≤
      ∫ mark in left..right, bound * mark⁻¹ := by
    apply intervalIntegral.integral_mono_on ordered integrable (reciprocal.const_mul bound)
    intro mark member
    rw [← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (bounded mark member) (leftPositive.trans_le member.1).le
  rw [intervalIntegral.integral_const_mul] at comparison
  calc
    _ ≤ (1 / 2 : ℝ) * (bound * ∫ mark in left..right, mark⁻¹) :=
      mul_le_mul_of_nonneg_left comparison (by norm_num)
    _ = bound * ((1 / 2 : ℝ) * ∫ mark in left..right, mark⁻¹) := by ring
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (halfReciprocalCell_le leftPositive ordered) boundNonnegative

#print axioms singletonIntegral_eq
#print axioms exteriorExtraCell_le

end

end UnifiedSievePilot.SprintCentralIntegral
