import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

namespace UnifiedSievePilot

open Real Set MeasureTheory

noncomputable section

/-- The density of the two long logarithms at a fixed sum and fixed gates. -/
def switchedLongGateDensity (total leftGate rightGate : ℝ) : ℝ :=
  if leftGate + rightGate < total then
    Real.log ((total - leftGate) * (total - rightGate) / (leftGate * rightGate)) / total
  else 0

/-- The two-gate density is continuous as a function of the total. -/
theorem switchedLongGateDensity_continuous {leftGate rightGate : ℝ}
    (leftPos : 0 < leftGate) (rightPos : 0 < rightGate) :
    Continuous (fun total => switchedLongGateDensity total leftGate rightGate) := by
  let cutoff (total : ℝ) := max total (leftGate + rightGate)
  have formula : (fun total => switchedLongGateDensity total leftGate rightGate) =
      fun total => log ((cutoff total - leftGate) * (cutoff total - rightGate) /
        (leftGate * rightGate)) / cutoff total := by
    funext total
    by_cases support : leftGate + rightGate < total
    · simp [switchedLongGateDensity, support, cutoff, max_eq_left support.le]
    · simp [switchedLongGateDensity, support, cutoff, max_eq_right (le_of_not_gt support),
        leftPos.ne', rightPos.ne', mul_comm]
  rw [formula]
  refine continuous_iff_continuousAt.mpr fun total => ?_
  have cutoffContinuous : Continuous cutoff := continuous_id.max continuous_const
  have gateSumLe : leftGate + rightGate ≤ cutoff total := le_max_right _ _
  have positive : 0 < cutoff total := by linarith
  have leftRemaining : 0 < cutoff total - leftGate := by linarith
  have rightRemaining : 0 < cutoff total - rightGate := by linarith
  have ratioContinuous : ContinuousAt (fun t => (cutoff t - leftGate) * (cutoff t - rightGate) /
      (leftGate * rightGate)) total := by
    fun_prop
  exact (ratioContinuous.log (div_pos (mul_pos leftRemaining rightRemaining)
    (mul_pos leftPos rightPos)).ne').div cutoffContinuous.continuousAt positive.ne'

private theorem logConvolution_primitive {total u : ℝ} (uPos : 0 < u) (remainingPos : 0 < total - u) :
    HasDerivAt (fun x => (log x - log (total - x)) / total) (1 / (u * (total - u))) u := by
  have totalPos : 0 < total := by linarith
  have remaining : HasDerivAt (fun x : ℝ => total - x) (-1) u := (hasDerivAt_id' u).const_sub total
  have derivative := ((Real.hasDerivAt_log uPos.ne').fun_sub
    (remaining.log remainingPos.ne')).div_const total
  have value : (u⁻¹ - (-1 : ℝ) / (total - u)) / total = 1 / (u * (total - u)) := by
    field_simp [uPos.ne', remainingPos.ne', totalPos.ne']
    ring
  simpa only [value] using derivative

/-- Integrating the two reciprocal logarithmic factors at a fixed sum gives
the long-gate density, with zero mass when the gates leave an empty interval. -/
theorem switchedLongGateDensity_eq_reciprocal_integral {total leftGate rightGate : ℝ}
    (leftPos : 0 < leftGate) (rightPos : 0 < rightGate) :
    switchedLongGateDensity total leftGate rightGate = ∫ u in Ioc leftGate (total - rightGate), 1 / (u * (total - u)) := by
  by_cases supported : leftGate + rightGate < total
  · have ordered : leftGate ≤ total - rightGate := by linarith
    have derivative (u : ℝ) (inside : u ∈ Icc leftGate (total - rightGate)) :
        HasDerivAt (fun x => (log x - log (total - x)) / total) (1 / (u * (total - u))) u :=
      logConvolution_primitive (leftPos.trans_le inside.1) (by linarith [inside.2])
    have integrable : IntervalIntegrable (fun u => 1 / (u * (total - u))) volume leftGate (total - rightGate) := by
      apply ContinuousOn.intervalIntegrable_of_Icc ordered
      intro u hu
      have uPos := leftPos.trans_le hu.1
      have remainingPos : 0 < total - u := by linarith [hu.2]
      apply ContinuousAt.continuousWithinAt
      fun_prop (disch := positivity)
    rw [← intervalIntegral.integral_of_le ordered,
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ordered
        (fun u hu => (derivative u hu).continuousAt.continuousWithinAt)
        (fun u hu => derivative u ⟨hu.1.le, hu.2.le⟩) integrable,
      switchedLongGateDensity, ite_eq_left supported]
    have leftRemaining : 0 < total - leftGate := by linarith
    have rightRemaining : 0 < total - rightGate := by linarith
    rw [Real.log_div (mul_ne_zero leftRemaining.ne' rightRemaining.ne') (mul_ne_zero leftPos.ne' rightPos.ne'),
      Real.log_mul leftRemaining.ne' rightRemaining.ne', Real.log_mul leftPos.ne' rightPos.ne',
      show total - (total - rightGate) = rightGate by ring]
    ring
  · have empty : Ioc leftGate (total - rightGate) = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro u inside
      exact supported (by linarith [inside.1, inside.2])
    simp [switchedLongGateDensity, supported, empty]

theorem switchedLongGateDensity_nonnegative {total leftGate rightGate : ℝ}
    (leftPos : 0 < leftGate) (rightPos : 0 < rightGate) :
    0 ≤ switchedLongGateDensity total leftGate rightGate := by
  rw [switchedLongGateDensity_eq_reciprocal_integral leftPos rightPos]
  apply MeasureTheory.setIntegral_nonneg measurableSet_Ioc
  intro u inside
  exact div_nonneg zero_le_one (mul_nonneg (leftPos.trans inside.1).le (by linarith [inside.2]))

private theorem logGate_ratio_div_mono {t s y z : ℝ}
    (yLower : 31 / 96 ≤ y) (zLower : 31 / 96 ≤ z)
    (support : y + z < t) (ordered : t ≤ s) (upper : s ≤ 31 / 32) :
    log ((t - y) / z) / t ≤ log ((s - y) / z) / s := by
  have tPos : 0 < t := by linarith
  have sPos := tPos.trans_le ordered
  have zPos : 0 < z := by linarith
  have aPos : 0 < (t - y) / z := div_pos (by linarith) zPos
  have bPos : 0 < (s - y) / z := div_pos (by linarith) zPos
  have linear := Real.log_le_sub_one_of_pos (div_pos aPos bPos)
  rw [Real.log_div aPos.ne' bPos.ne'] at linear
  have identity : 1 - ((t - y) / z) / ((s - y) / z) = (s - t) / (s - y) := by
    field_simp [zPos.ne', show s - y ≠ 0 by linarith]
    ring
  have lift : (s - t) / (s - y) ≤ log ((s - y) / z) - log ((t - y) / z) := by
    rw [← identity]
    linarith
  have logarithm : log ((t - y) / z) ≤ 1 := by
    apply (Real.log_le_sub_one_of_pos aPos).trans
    have : (t - y) / z ≤ 2 := (div_le_iff₀ zPos).mpr (by linarith)
    linarith
  have first : log ((t - y) / z) * (s - t) ≤ s - t := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right logarithm (sub_nonneg.mpr ordered)
  have second : (s - t) / t ≤ (s - t) / (s - y) :=
    div_le_div_of_nonneg_left (sub_nonneg.mpr ordered) (by linarith) (by linarith)
  have finalBound := (div_le_div_of_nonneg_right first tPos.le).trans (second.trans lift)
  have multiplied := (div_le_iff₀ tPos).mp finalBound
  apply (div_le_div_iff₀ tPos sPos).mpr
  nlinarith only [multiplied]

/-- Over the physical radial range, increasing the total logarithm increases
the two-long-prime density for every admissible choice of gates. -/
theorem switchedLongGateDensity_mono_total_through {t s y z : ℝ}
    (yLower : 31 / 96 ≤ y) (zLower : 31 / 96 ≤ z)
    (ordered : t ≤ s) (upper : s ≤ 31 / 32) :
    switchedLongGateDensity t y z ≤ switchedLongGateDensity s y z := by
  by_cases support : y + z < t
  · have ys : 0 < y := by linarith
    have zs : 0 < z := by linarith
    have supported := support.trans_le ordered
    have split (u : ℝ) (hu : y + z < u) :
        switchedLongGateDensity u y z =
          log ((u - y) / z) / u + log ((u - z) / y) / u := by
      unfold switchedLongGateDensity
      rw [ite_eq_left hu, ← add_div, ← Real.log_mul (div_pos (by linarith) zs).ne'
        (div_pos (by linarith) ys).ne', div_mul_div_comm, mul_comm z y]
    rw [split t support, split s supported]
    exact add_le_add (logGate_ratio_div_mono yLower zLower support ordered upper)
      (logGate_ratio_div_mono zLower yLower (by linarith) ordered upper)
  · rw [switchedLongGateDensity, ite_eq_right support]
    exact switchedLongGateDensity_nonnegative (by linarith) (by linarith)

theorem switchedLongGateDensity_mono_total {t s y z : ℝ}
    (yLower : 31 / 96 ≤ y) (zLower : 31 / 96 ≤ z)
    (ordered : t ≤ s) (upper : s ≤ 1 - 3 / 32) :
    switchedLongGateDensity t y z ≤ switchedLongGateDensity s y z :=
  switchedLongGateDensity_mono_total_through yLower zLower ordered (upper.trans (by norm_num))

theorem switchedLongGateDensity_anti_gates {total first second largerFirst largerSecond : ℝ}
    (firstPositive : 0 < first) (secondPositive : 0 < second)
    (firstOrder : first ≤ largerFirst) (secondOrder : second ≤ largerSecond) :
    switchedLongGateDensity total largerFirst largerSecond ≤ switchedLongGateDensity total first second := by
  rw [switchedLongGateDensity_eq_reciprocal_integral (firstPositive.trans_le firstOrder)
    (secondPositive.trans_le secondOrder),
    switchedLongGateDensity_eq_reciprocal_integral firstPositive secondPositive]
  by_cases ordered : first ≤ total - second
  · have integrable : IntervalIntegrable (fun u => 1 / (u * (total - u))) volume first (total - second) := by
      apply ContinuousOn.intervalIntegrable_of_Icc ordered
      intro u hu
      have uPos := firstPositive.trans_le hu.1
      have remainingPos : 0 < total - u := by linarith [hu.2]
      apply ContinuousAt.continuousWithinAt
      fun_prop (disch := positivity)
    apply setIntegral_mono_set integrable.1
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      exact div_nonneg zero_le_one (mul_nonneg (firstPositive.trans hu.1).le (by linarith [hu.2]))
    · apply Filter.Eventually.of_forall
      intro u hu
      exact ⟨firstOrder.trans_lt hu.1, by linarith [hu.2]⟩
  · have empty₁ : Ioc first (total - second) = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro u member
      linarith [member.1, member.2]
    have empty₂ : Ioc largerFirst (total - largerSecond) = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro u member
      linarith [member.1, member.2]
    simp [empty₁, empty₂]

#print axioms switchedLongGateDensity_mono_total
#print axioms switchedLongGateDensity_mono_total_through
#print axioms switchedLongGateDensity_anti_gates
#print axioms switchedLongGateDensity_eq_reciprocal_integral

end
end UnifiedSievePilot

