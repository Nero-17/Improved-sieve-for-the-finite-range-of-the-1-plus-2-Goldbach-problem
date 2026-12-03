import ChenSections.MiddleRevisedCentralFrequencyOuter
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

namespace ChenSections.MiddleRevised

open Finset MeasureTheory Real Set intervalIntegral
open scoped BigOperators

noncomputable section

private theorem commonFrequency_sqrt_tail_integral {p X : ℝ} (pPos : 0 < p) (ordered : p ≤ X) :
    (∫ t in p..X, 1 / (t * sqrt t)) = 2 * (sqrt p)⁻¹ - 2 * (sqrt X)⁻¹ := by
  have XPos := pPos.trans_le ordered
  have avoidsZero : (0 : ℝ) ∉ uIcc p X := by rw [uIcc_of_le ordered]; exact fun h => pPos.not_ge h.1
  have integral := integral_rpow (a := p) (b := X) (r := (-3 / 2 : ℝ)) (Or.inr ⟨by norm_num, avoidsZero⟩)
  rw [show (-3 / 2 : ℝ) + 1 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg XPos.le, Real.rpow_neg pPos.le,
    ← Real.sqrt_eq_rpow X, ← Real.sqrt_eq_rpow p] at integral
  calc
    _ = ∫ t in p..X, t ^ (-3 / 2 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro t member
      rw [uIcc_of_le ordered] at member
      have tPos := pPos.trans_le member.1
      change 1 / (t * sqrt t) = t ^ (-3 / 2 : ℝ)
      rw [show (-3 / 2 : ℝ) = -(1 + 1 / 2 : ℝ) by norm_num,
        Real.rpow_neg tPos.le, Real.rpow_add tPos, Real.rpow_one, ← Real.sqrt_eq_rpow, one_div]
    _ = _ := integral.trans (by ring)

private theorem commonFrequency_sqrt_tail_cut {lower p X : ℝ} (lowerPos : 0 < lower)
    (lowerGate : lower ≤ p) (upperGate : p ≤ X) :
    (∫ t in lower..X, if p < t then 1 / (t * sqrt t) else 0) = 2 * (sqrt p)⁻¹ - 2 * (sqrt X)⁻¹ := by
  have indicator_eq : (fun t : ℝ => if p < t then 1 / (t * sqrt t) else 0) =
      (Ioi p).indicator (fun t : ℝ => 1 / (t * sqrt t)) := by funext t; simp only [Set.indicator_apply, Set.mem_Ioi]
  have intersection : Ioc lower X ∩ Ioi p = Ioc p X := by
    ext t
    simp only [mem_inter_iff, Set.mem_Ioc, Set.mem_Ioi]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨lowerGate.trans_lt h.1, h.2⟩, h.1⟩⟩
  rw [indicator_eq, intervalIntegral.integral_of_le (lowerGate.trans upperGate), setIntegral_indicator measurableSet_Ioi,
    intersection, ← intervalIntegral.integral_of_le upperGate]
  exact commonFrequency_sqrt_tail_integral (lowerPos.trans_le lowerGate) upperGate

private theorem commonFrequency_sqrtLog_hasDerivAt {t : ℝ} (oneLt : 1 < t) :
    HasDerivAt (fun x : ℝ => 2 * sqrt x / log x) ((1 - 2 / log t) / (sqrt t * log t)) t := by
  have tPos : 0 < t := zero_lt_one.trans oneLt
  have rootPos := sqrt_pos.mpr tPos
  have logPos := log_pos oneLt
  have ratio : 2 * sqrt t * t⁻¹ = 2 * (sqrt t)⁻¹ := by
    rw [← div_eq_mul_inv, ← div_eq_mul_inv]
    apply (div_eq_div_iff tPos.ne' rootPos.ne').mpr
    rw [mul_assoc (2 : ℝ), mul_self_sqrt tPos.le]
  have derived := ((Real.hasDerivAt_sqrt tPos.ne').const_mul 2).div (Real.hasDerivAt_log tPos.ne') logPos.ne'
  convert derived using 1
  simp only [ratio]
  field_simp [logPos.ne', rootPos.ne']

private theorem commonFrequency_integral_invSqrtLog_le {gate X : ℝ} (gateLower : 2 < gate)
    (ordered : exp gate ≤ X) :
    (∫ t in exp gate..X, 1 / (sqrt t * log t)) ≤ 2 * sqrt X / ((1 - 2 / gate) * log X) := by
  have gatePos : 0 < gate := zero_lt_two.trans gateLower
  have slopePos : 0 < 1 - 2 / gate := sub_pos.mpr ((div_lt_one gatePos).mpr gateLower)
  have pointOne (x : ℝ) (member : x ∈ Icc (exp gate) X) : 1 < x :=
    ((one_lt_exp_iff.mpr gatePos).trans_le member.1)
  have continuous : ContinuousOn (fun t : ℝ => 1 / (sqrt t * log t)) (Icc (exp gate) X) := by
    intro t member
    have tPos : 0 < t := zero_lt_one.trans (pointOne t member)
    have logPositive := log_pos (pointOne t member)
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch := positivity)
  have derivativeContinuous : ContinuousOn (fun t : ℝ => (1 - 2 / log t) / (sqrt t * log t)) (Icc (exp gate) X) := by
    intro t member
    have tPos : 0 < t := zero_lt_one.trans (pointOne t member)
    have logPositive := log_pos (pointOne t member)
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch := positivity)
  have integrable := continuous.intervalIntegrable_of_Icc ordered (μ := volume)
  have derivativeIntegrable := derivativeContinuous.intervalIntegrable_of_Icc ordered (μ := volume)
  have comparison := intervalIntegral.integral_mono_on ordered (integrable.const_mul (1 - 2 / gate))
    derivativeIntegrable (fun t member => by
      have tPos : 0 < t := zero_lt_one.trans (pointOne t member)
      have logPositive := log_pos (pointOne t member)
      have logLower : gate ≤ log t := by simpa only [log_exp] using log_le_log (exp_pos _) member.1
      have fraction : 2 / log t ≤ 2 / gate := div_le_div_of_nonneg_left (by norm_num) gatePos logLower
      calc
        _ = (1 - 2 / gate) / (sqrt t * log t) := by ring
        _ ≤ _ := div_le_div_of_nonneg_right (sub_le_sub_left fraction 1) (by positivity))
  have primitive : (∫ t in exp gate..X, (1 - 2 / log t) / (sqrt t * log t)) =
      2 * sqrt X / log X - 2 * sqrt (exp gate) / gate := by
    calc
      _ = 2 * sqrt X / log X - 2 * sqrt (exp gate) / log (exp gate) := by
        apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ => 2 * sqrt t / log t)
        · intro t member
          rw [uIcc_of_le ordered] at member
          exact commonFrequency_sqrtLog_hasDerivAt (pointOne t member)
        · exact derivativeIntegrable
      _ = _ := by rw [log_exp]
  rw [intervalIntegral.integral_const_mul, primitive] at comparison
  rw [mul_comm (1 - 2 / gate) (log X), ← div_div]
  apply (le_div_iff₀ slopePos).mpr
  rw [mul_comm]
  exact comparison.trans (sub_le_self _ (by positivity))

/-- The weighted companion sum uses the frozen prime-count cap with the exact R009 coefficient. -/
theorem commonFrequency_companion_sum_le {freeze X : ℝ} (freezeLower : 90 ≤ freeze) (XPos : 0 < X)
    (topLog : (1 - 2 * (31 / 96)) * freeze ≤ log X) (points : Finset ℕ)
    (support : ∀ p ∈ points, exp (3 / 32 * freeze - 1 / 80) ≤ (p : ℝ) ∧ (p : ℝ) ≤ X)
    (primeCount : ∀ t ∈ Icc (exp (3 / 32 * freeze - 1 / 80)) X,
      ((points.filter (fun p : ℕ => (p : ℝ) ≤ t)).card : ℝ) ≤
        (1 + 1.5 / (3 / 32 * freeze - 1 / 80)) * t / log t) :
    4 * (∑ p ∈ points, (sqrt X / sqrt (p : ℝ) - 1)) ≤ commonFrequencyShortCompanionCoefficient freeze * X := by
  classical
  let gate := 3 / 32 * freeze - 1 / 80
  let prefixCoefficient := 1 + 1.5 / gate
  have gateLower : 2 < gate := by dsimp [gate]; linarith
  have gatePos : 0 < gate := zero_lt_two.trans gateLower
  have slopePos : 0 < 1 - 2 / gate := sub_pos.mpr ((div_lt_one gatePos).mpr gateLower)
  have topPos : 0 < (1 - 2 * (31 / 96)) * freeze := by linarith
  have gateLe : gate ≤ (1 - 2 * (31 / 96)) * freeze := by dsimp [gate]; linarith
  have ordered : exp gate ≤ X := by rw [← exp_log XPos]; exact exp_le_exp.mpr (gateLe.trans topLog)
  have prefixNonneg : 0 ≤ prefixCoefficient := by dsimp [prefixCoefficient]; positivity
  let kernel (t : ℝ) := 1 / (t * sqrt t)
  let integrand (t : ℝ) := ∑ p ∈ points, if (p : ℝ) < t then kernel t else 0
  have kernelContinuous : ContinuousOn kernel (Icc (exp gate) X) := by
    intro t member
    have tPos := (exp_pos gate).trans_le member.1
    apply ContinuousAt.continuousWithinAt
    dsimp [kernel]
    fun_prop (disch := positivity)
  have summand (p : ℕ) : IntervalIntegrable (fun t => if (p : ℝ) < t then kernel t else 0) volume (exp gate) X := by
    have indicatorEq : (fun t : ℝ => if (p : ℝ) < t then kernel t else 0) =
        (Set.Ioi (p : ℝ)).indicator kernel := by
      funext t
      by_cases member : t ∈ Set.Ioi (p : ℝ)
      · rw [Set.indicator_of_mem member, ite_eq_left (Set.mem_Ioi.mp member)]
      · rw [Set.indicator_of_notMem member, ite_eq_right (fun h => member (Set.mem_Ioi.mpr h))]
    rw [indicatorEq]
    exact intervalIntegrable_iff.mpr ((kernelContinuous.intervalIntegrable_of_Icc ordered).def'.indicator measurableSet_Ioi)
  have sumIntegrable : IntervalIntegrable integrand volume (exp gate) X := by
    convert (IntervalIntegrable.sum points (fun p _ => summand p)) using 1
    funext t
    simp only [integrand, Finset.sum_apply]
  have upperContinuous : ContinuousOn (fun t : ℝ => prefixCoefficient * (1 / (sqrt t * log t))) (Icc (exp gate) X) := by
    intro t member
    have tOne := (one_lt_exp_iff.mpr gatePos).trans_le member.1
    have tPos := zero_lt_one.trans tOne
    have logPositive := log_pos tOne
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch := positivity)
  have pointwise (t : ℝ) (member : t ∈ Icc (exp gate) X) :
      integrand t ≤ prefixCoefficient * (1 / (sqrt t * log t)) := by
    have tOne := (one_lt_exp_iff.mpr gatePos).trans_le member.1
    have tPos := zero_lt_one.trans tOne
    have logPositive := log_pos tOne
    have rootPos := sqrt_pos.mpr tPos
    have inclusion : points.filter (fun p : ℕ => (p : ℝ) < t) ⊆
        points.filter (fun p : ℕ => (p : ℝ) ≤ t) := by
      intro p member
      obtain ⟨inPoints, below⟩ := Finset.mem_filter.mp member
      exact Finset.mem_filter.mpr ⟨inPoints, below.le⟩
    have countLe : ((points.filter (fun p : ℕ => (p : ℝ) < t)).card : ℝ) ≤
        ((points.filter (fun p : ℕ => (p : ℝ) ≤ t)).card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card inclusion)
    unfold integrand
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    calc
      _ ≤ (prefixCoefficient * t / log t) * kernel t :=
        mul_le_mul_of_nonneg_right (countLe.trans (primeCount t member)) (by unfold kernel; positivity)
      _ = _ := by unfold kernel; field_simp [tPos.ne', rootPos.ne', logPositive.ne']
  have compare := intervalIntegral.integral_mono_on ordered sumIntegrable
    (upperContinuous.intervalIntegrable_of_Icc ordered) pointwise
  rw [intervalIntegral.integral_const_mul] at compare
  have sumEq : (∑ p ∈ points, (sqrt X / sqrt (p : ℝ) - 1)) = (sqrt X / 2) * (∫ t in exp gate..X, integrand t) := by
    unfold integrand
    rw [intervalIntegral.integral_finsetSum (fun p _ => summand p), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p member
    have pPos := (exp_pos gate).trans_le (support p member).1
    unfold kernel
    rw [commonFrequency_sqrt_tail_cut (exp_pos gate) (support p member).1 (support p member).2]
    field_simp [(sqrt_pos.mpr pPos).ne', (sqrt_pos.mpr XPos).ne']
  have logarithmic := commonFrequency_integral_invSqrtLog_le gateLower ordered
  calc
    _ ≤ 4 * ((sqrt X / 2) * (prefixCoefficient * (2 * sqrt X / ((1 - 2 / gate) * log X)))) := by
      rw [sumEq]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (compare.trans (mul_le_mul_of_nonneg_left logarithmic prefixNonneg)) (by positivity)) (by norm_num)
    _ = 4 * prefixCoefficient * X / ((1 - 2 / gate) * log X) := by
      rw [show (4 : ℝ) * (sqrt X / 2 * (prefixCoefficient * (2 * sqrt X / ((1 - 2 / gate) * log X)))) =
        4 * prefixCoefficient * (sqrt X * sqrt X) / ((1 - 2 / gate) * log X) by ring, mul_self_sqrt XPos.le]
    _ ≤ 4 * prefixCoefficient * X / ((1 - 2 / gate) * ((1 - 2 * (31 / 96)) * freeze)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (mul_le_mul_of_nonneg_left topLog slopePos.le)
    _ = _ := by unfold commonFrequencyShortCompanionCoefficient prefixCoefficient gate; ring

#print axioms commonFrequency_companion_sum_le

end

end ChenSections.MiddleRevised
