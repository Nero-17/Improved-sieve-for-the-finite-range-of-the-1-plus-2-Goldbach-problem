import ChenSections.UpperMassProof
import ChenTheorem.Lemma9.LinearSieve.InitialConstantCalibration

/-! Identification of the method-of-steps construction with the convergent
Rosser series. The upstream calibration uses its proved Laplace transform. -/

namespace ChenSections.UpperMassProof

noncomputable section

open Real Set MeasureTheory Chen.LinearSieve
open scoped Topology

private def seriesUpper (s : ℝ) : ℝ :=
  if s ≤ 3 then sieveConstant / s else upperLinearSieveFunction s

private def seriesLower (s : ℝ) : ℝ :=
  if s ≤ 2 then 0 else lowerLinearSieveFunction s

private theorem seriesUpper_eq {s : ℝ} (hs : 1 < s) : seriesUpper s = upperLinearSieveFunction s := by
  unfold seriesUpper
  split
  · rename_i h3
    exact (upperLinearSieveFunction_initial_calibrated s hs h3).symm
  · rfl

private theorem seriesLower_eq {s : ℝ} (hs : 2 ≤ s) : seriesLower s = lowerLinearSieveFunction s := by
  unfold seriesLower
  split
  · rename_i h2
    have := le_antisymm hs h2
    subst s
    exact lowerLinearSieveFunction_two.symm
  · rfl

private theorem continuousOn_seriesUpper : ContinuousOn seriesUpper (Ici 1) := by
  intro s hs
  by_cases h : 1 < s
  · apply (continuousOn_upperLinearSieveFunction.continuousAt (isOpen_Ioi.mem_nhds h)).continuousWithinAt.congr_of_eventuallyEq
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds h)] with t ht
      exact seriesUpper_eq ht
    · exact seriesUpper_eq h
  · have he : s = 1 := le_antisymm (le_of_not_gt h) hs
    subst s
    have hc : ContinuousAt (fun t : ℝ => sieveConstant / t) 1 := by fun_prop (disch := norm_num)
    apply hc.continuousWithinAt.congr_of_eventuallyEq
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (1:ℝ)<3))] with t ht
      simp [seriesUpper, (show t ≤ 3 from (show t < 3 from ht).le)]
    · norm_num [seriesUpper]

private theorem continuousOn_seriesLower : ContinuousOn seriesLower (Ici 2) :=
  continuousOn_lowerLinearSieveFunction.congr (fun _ hx => seriesLower_eq hx)

private theorem seriesUpper_delay {s : ℝ} (hs : 3 ≤ s) :
    s * seriesUpper s = sieveConstant + ∫ u in (2 : ℝ)..(s-1), seriesLower u := by
  have hcont : ContinuousOn (fun w => w * upperLinearSieveFunction w) (Icc 3 s) :=
    continuousOn_id.mul (continuousOn_upperLinearSieveFunction.mono
      (fun w hw => show (1:ℝ)<w by linarith [hw.1]))
  have hcomp : ContinuousOn (fun w => seriesLower (w-1)) (Icc 3 s) :=
    continuousOn_seriesLower.comp (continuousOn_id.sub continuousOn_const)
      (fun w hw => show 2 ≤ w-1 by linarith [hw.1])
  have hD := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs hcont
    (f' := fun w => seriesLower (w-1))
    (fun w hw => by
      rw [seriesLower_eq (by linarith [hw.1])]
      exact hasDerivAt_mul_upperLinearSieveFunction w hw.1)
    (hcomp.intervalIntegrable_of_Icc hs)
  rw [intervalIntegral.integral_comp_sub_right seriesLower 1] at hD
  rw [seriesUpper_eq (by linarith), upperLinearSieveFunction_initial_calibrated 3 (by norm_num) le_rfl] at *
  norm_num [sieveConstant] at hD ⊢
  linarith

private theorem seriesLower_delay {s : ℝ} (hs : 2 ≤ s) :
    s * seriesLower s = ∫ u in (1 : ℝ)..(s-1), seriesUpper u := by
  have hcont : ContinuousOn (fun w => w * lowerLinearSieveFunction w) (Icc 2 s) :=
    continuousOn_id.mul (continuousOn_lowerLinearSieveFunction.mono (fun _ hw => hw.1))
  have hcomp : ContinuousOn (fun w => seriesUpper (w-1)) (Icc 2 s) :=
    continuousOn_seriesUpper.comp (continuousOn_id.sub continuousOn_const)
      (fun w hw => show 1 ≤ w-1 by linarith [hw.1])
  have hD := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs hcont
    (f' := fun w => seriesUpper (w-1))
    (fun w hw => by
      rw [seriesUpper_eq (by linarith [hw.1])]
      exact hasDerivAt_mul_lowerLinearSieveFunction w hw.1)
    (hcomp.intervalIntegrable_of_Icc hs)
  rw [intervalIntegral.integral_comp_sub_right seriesUpper 1] at hD
  rw [seriesLower_eq hs]
  rw [lowerLinearSieveFunction_two] at hD
  norm_num at hD
  exact hD.symm

private theorem profiles_eq_series (n : ℕ) (s : ℝ) (hs : 1 ≤ s) (hn : s ≤ n+2) :
    (profiles n).1 s = seriesUpper s ∧ (profiles n).2 s = seriesLower s := by
  induction n generalizing s with
  | zero =>
    have hs2 : s ≤ 2 := by norm_num at hn; exact hn
    simp [profiles, seriesUpper, seriesLower, hs2, (by linarith : s ≤ 3)]
  | succ n ih =>
    push_cast at hn
    have hspos : 0 < s := by linarith
    constructor
    · by_cases h3 : s ≤ 3
      · simp [profiles, seriesUpper, h3, max_eq_left (by linarith : s-1 ≤ 2)]
      · change (sieveConstant + ∫ t in (2:ℝ)..max 2 (s-1), (profiles n).2 t)/s = _
        rw [max_eq_right (by linarith)]
        apply (div_eq_iff hspos.ne').mpr
        rw [mul_comm, seriesUpper_delay (le_of_not_ge h3)]
        congr 1
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le (by linarith)] at ht
        exact (ih t (by linarith [ht.1]) (by linarith [ht.2])).2
    · by_cases h2 : s ≤ 2
      · simp [profiles, seriesLower, h2, max_eq_left (by linarith : s-1 ≤ 1)]
      · change (∫ t in (1:ℝ)..max 1 (s-1), (profiles n).1 t)/s = _
        rw [max_eq_right (by linarith)]
        apply (div_eq_iff hspos.ne').mpr
        rw [mul_comm, seriesLower_delay (le_of_not_ge h2)]
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le (by linarith)] at ht
        exact (ih t ht.1 (by linarith [ht.2])).1

theorem upperFunction_eq_Rosser {s : ℝ} (hs : 1 < s) :
    upperFunction s = upperLinearSieveFunction s :=
  (profiles_eq_series ⌈s⌉₊ s hs.le (by linarith [Nat.le_ceil s])).1.trans (seriesUpper_eq hs)

theorem lowerFunction_eq_Rosser {s : ℝ} (hs : 2 ≤ s) :
    lowerFunction s = lowerLinearSieveFunction s :=
  (profiles_eq_series ⌈s⌉₊ s (by linarith) (by linarith [Nat.le_ceil s])).2.trans (seriesLower_eq hs)

theorem lowerFunction_bounds {s : ℝ} (hs : 2 ≤ s) : 0 ≤ lowerFunction s ∧ lowerFunction s ≤ 1 := by
  rw [lowerFunction_eq_Rosser hs]
  exact lowerLinearSieveFunction_bounds s hs

theorem upperFunction_ge_one {s : ℝ} (hs : 1 ≤ s) : 1 ≤ upperFunction s := by
  rcases hs.eq_or_lt with h | h
  · subst s
    have hi := upper_initial (s := 1) (by norm_num)
    have hC := linearSieveInitialConstant_ge_three
    rw [linearSieveInitialConstant_eq_two_exp_eulerMascheroni] at hC
    simp only [one_mul, sieveConstant] at hi
    linarith
  · rw [upperFunction_eq_Rosser h]
    exact upperLinearSieveFunction_ge_one s h

end

end ChenSections.UpperMassProof
