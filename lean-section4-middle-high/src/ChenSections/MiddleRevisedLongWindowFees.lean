import ChenSections.Section4SpectralArea
import ChenSections.Section4SpectralEnvelope
import ChenSections.Section4SpectralSharpDecay
import ChenSections.Section4SpectralMangoldt
import ChenSections.Section4SpectralPowers
import ChenSections.LowerRowProofTrans

namespace ChenSections.MiddleRevised

open MeasureTheory Set intervalIntegral Section4Spectrum Zeta23 Zeta23.ThmE DirichletWindowFormula
open scoped Interval

noncomputable section

/-- The plateau mass and the two areas obtained by freezing the reciprocal on each ramp. -/
def longWindowAreaCap (W : Window) : ℝ :=
  Real.log (W.last / W.first) + (W.first - W.left) / (2 * W.left) +
    (W.right - W.last) / (2 * W.last)

private theorem area_eq_three_integrals (W : Window) :
    W.area = (∫ x in W.left..W.first, W.weight x) +
      (∫ x in W.first..W.last, W.weight x) + (∫ x in W.last..W.right, W.weight x) := by
  have continuous := W.continuous_weight
  rw [← W.integral_weight,
    intervalIntegral.integral_add_adjacent_intervals (continuous.intervalIntegrable W.left W.first)
      (continuous.intervalIntegrable W.first W.last),
    intervalIntegral.integral_add_adjacent_intervals (continuous.intervalIntegrable W.left W.last)
      (continuous.intervalIntegrable W.last W.right),
    intervalIntegral.integral_of_le (W.lower.le.trans (W.plateau.trans W.upper.le))]
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  change ¬(W.left < x ∧ x ≤ W.right) at hx
  rcases not_and_or.mp hx with below | above
  · simp [Window.weight, W.left_zero (le_of_not_gt below)]
  · simp [Window.weight, W.right_zero (le_of_not_ge above)]

theorem area_le_longWindowAreaCap (W : Window) : W.area ≤ longWindowAreaCap W := by
  have firstPositive := W.positive.trans W.lower
  have lastPositive := firstPositive.trans_le W.plateau
  have lowerWidth := sub_pos.mpr W.lower
  have upperWidth := sub_pos.mpr W.upper
  have rising (x : ℝ) (hx : x ∈ Icc W.left W.first) :
      W.weight x ≤ (x - W.left) / ((W.first - W.left) * W.left) := by
    have xPositive := W.positive.trans_le hx.1
    rw [W.rising hx, show 1 / (W.first - W.left) + (-W.left / (W.first - W.left)) / x =
        (x - W.left) / ((W.first - W.left) * x) by
      field_simp [lowerWidth.ne', xPositive.ne']
      ring]
    exact div_le_div_of_nonneg_left (sub_nonneg.mpr hx.1) (mul_pos lowerWidth W.positive)
      (mul_le_mul_of_nonneg_left hx.1 lowerWidth.le)
  have falling (x : ℝ) (hx : x ∈ Icc W.last W.right) :
      W.weight x ≤ (W.right - x) / ((W.right - W.last) * W.last) := by
    have xPositive := lastPositive.trans_le hx.1
    rw [W.falling hx, show -1 / (W.right - W.last) + (W.right / (W.right - W.last)) / x =
        (W.right - x) / ((W.right - W.last) * x) by
      field_simp [upperWidth.ne', xPositive.ne']
      ring]
    exact div_le_div_of_nonneg_left (sub_nonneg.mpr hx.2) (mul_pos upperWidth lastPositive)
      (mul_le_mul_of_nonneg_left hx.1 upperWidth.le)
  have leftTriangle :
      (∫ x in W.left..W.first, (x - W.left) / ((W.first - W.left) * W.left)) =
        (W.first - W.left) / (2 * W.left) := by
    rw [intervalIntegral.integral_div, intervalIntegral.integral_sub
      (f := fun x : ℝ => x) (g := fun _ => W.left)
      (continuous_id.intervalIntegrable _ _) intervalIntegrable_const,
      integral_id, intervalIntegral.integral_const]
    simp only [smul_eq_mul]
    field_simp [lowerWidth.ne', W.positive.ne']
    ring
  have rightTriangle :
      (∫ x in W.last..W.right, (W.right - x) / ((W.right - W.last) * W.last)) =
        (W.right - W.last) / (2 * W.last) := by
    rw [intervalIntegral.integral_div, intervalIntegral.integral_sub
      (f := fun _ => W.right) (g := fun x : ℝ => x)
      intervalIntegrable_const (continuous_id.intervalIntegrable _ _),
      integral_id, intervalIntegral.integral_const]
    simp only [smul_eq_mul]
    field_simp [upperWidth.ne', lastPositive.ne']
    ring
  have leftBound := intervalIntegral.integral_mono_on (μ := volume)
    (g := fun x : ℝ => (x - W.left) / ((W.first - W.left) * W.left)) W.lower.le
    (W.continuous_weight.intervalIntegrable W.left W.first)
    (((continuous_id.sub continuous_const).div_const ((W.first - W.left) * W.left)).intervalIntegrable
      W.left W.first) rising
  have rightBound := intervalIntegral.integral_mono_on (μ := volume)
    (g := fun x : ℝ => (W.right - x) / ((W.right - W.last) * W.last)) W.upper.le
    (W.continuous_weight.intervalIntegrable W.last W.right)
    (((continuous_const.sub continuous_id).div_const ((W.right - W.last) * W.last)).intervalIntegrable
      W.last W.right) falling
  have plateau : (∫ x in W.first..W.last, W.weight x) = Real.log (W.last / W.first) := by
    refine (intervalIntegral.integral_congr (g := fun x => 1 / x) ?_).trans
      (LowerSwitchedProofEnvelopeIntegrals.four_integrals firstPositive firstPositive W.plateau).1
    intro x hx
    simpa only [zero_add] using W.flat (uIcc_of_le W.plateau ▸ hx)
  rw [leftTriangle] at leftBound
  rw [rightTriangle] at rightBound
  rw [area_eq_three_integrals W, plateau, longWindowAreaCap]
  linarith only [leftBound, rightBound]

/-- At frequency zero the area estimate supplies the value of the Fourier envelope. -/
def longWindowTransformEnvelope (W : Window) (height : ℝ) : ℝ :=
  if height = 0 then longWindowAreaCap W else
    min (longWindowAreaCap W) (min ((2 / W.first) / |height|)
      ((2 / ((W.first - W.left) * W.left) + 2 / W.first^2 +
        2 / ((W.right - W.last) * W.last)) / height^2))

theorem transform_le_longWindowTransformEnvelope (W : Window) (height : ℝ) :
    ‖W.transform height‖ ≤ longWindowTransformEnvelope W height := by
  have areaBound := (W.transform_area height).trans (area_le_longWindowAreaCap W)
  by_cases zero : height = 0
  · simpa only [longWindowTransformEnvelope, ite_eq_left zero] using areaBound
  rw [longWindowTransformEnvelope, ite_eq_right zero]
  refine le_min areaBound (le_min (W.first_decay zero) ?_)
  apply (le_div_iff₀ (sq_pos_of_ne_zero zero)).mpr
  exact W.verifier_second_decay height

/-- The trivial-zero term in the finite Mangoldt column is controlled by the same area cap. -/
theorem mangoldt_bound_longWindowAreaCap (W : Window) [GeneralizedRiemannHypothesis] {q N : ℕ}
    [NeZero q] (χ : DirichletCharacter ℂ q) (conductor : 1 < q) (primitive : χ.IsPrimitive)
    (height : ℝ) (cutoffPositive : 0 < N) (cutoff : W.right ≤ Real.log N) :
    let zeros := LZeros (LSeam_of conductor primitive)
    ‖W.mangoldtColumn χ N height‖ ≤
      (∑' ρ : zeros.carrier, (zeros.mult ρ : ℝ) * ‖W.transform (ρ.val.im - height)‖) +
        longWindowAreaCap W * Real.exp (-W.left / 2) / (1 - Real.exp (-2 * W.left)) := by
  apply (W.mangoldt_bound χ conductor primitive height cutoffPositive cutoff).trans
  apply add_le_add le_rfl
  apply div_le_div_of_nonneg_right
  · exact mul_le_mul_of_nonneg_right (area_le_longWindowAreaCap W) (Real.exp_pos _).le
  · exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith [W.positive]))

section PrimePowerFee

open Section4Spectrum.Window

set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

private theorem certified_exp_le (x upper : ℚ)
    (valid : (LowerRowProof.Bound.exponential x).valid = true)
    (bound : (LowerRowProof.Bound.exponential x).hi ≤ upper) :
    Real.exp (x : ℝ) ≤ (upper : ℝ) :=
  ((LowerRowProof.Bound.exponential x).sound valid).2.trans (Rat.cast_le.mpr bound)

private theorem exp_five_halves_le : Real.exp (5 / 2) ≤ 12.2 := by
  have bound := certified_exp_le (5 / 2) 12.2 (by decide +kernel) (by decide +kernel)
  norm_num at bound ⊢
  exact bound

private theorem endpointError_le_r009 {c x : ℝ} (cap : c ≤ 0.48) (lower : 7.4 ≤ x) (upper : x ≤ 13) :
    Section4Windows.endpointError c x ≤ 0.12 * x * Real.exp (-x / 2) := by
  have positive : 0 < x := by linarith
  have bound : 0.48 * Real.exp (x / 4) + 0.36 ≤ 0.12 * x^2 := by
    rcases le_or_gt x 10 with small | large
    · have expBound := (Real.exp_le_exp.mpr (show x / 4 ≤ 5 / 2 by linarith)).trans exp_five_halves_le
      have square := pow_le_pow_left₀ (by norm_num : 0 ≤ (7.4 : ℝ)) lower 2
      linarith only [expBound, square]
    rcases le_or_gt x 12 with middle | largest
    · have expThree : Real.exp 3 ≤ 20.1 := by
        have estimate := certified_exp_le 3 20.1 (by decide +kernel) (by decide +kernel)
        norm_num at estimate ⊢
        exact estimate
      have expBound := (Real.exp_le_exp.mpr (show x / 4 ≤ 3 by linarith)).trans expThree
      have square := pow_le_pow_left₀ (by norm_num : 0 ≤ (10 : ℝ)) large.le 2
      linarith only [expBound, square]
    · have expThirteenQuarters : Real.exp (13 / 4) ≤ 26 := by
        have estimate := certified_exp_le (13 / 4) 26 (by decide +kernel) (by decide +kernel)
        norm_num at estimate ⊢
        exact estimate
      have expBound := (Real.exp_le_exp.mpr (show x / 4 ≤ 13 / 4 by linarith)).trans expThirteenQuarters
      have square := pow_le_pow_left₀ (by norm_num : 0 ≤ (12 : ℝ)) largest.le 2
      linarith only [expBound, square]
  have scaled := mul_le_mul_of_nonneg_right
    ((add_le_add (mul_le_mul_of_nonneg_right cap (Real.exp_pos _).le) le_rfl).trans bound)
    (Real.exp_pos (-x / 2)).le
  have product : Real.exp (x / 4) * Real.exp (-x / 2) = Real.exp (-x / 4) := by
    rw [← Real.exp_add]
    congr 1
    ring
  unfold Section4Windows.endpointError
  apply (div_le_iff₀ positive).mpr
  calc
    _ = (c * Real.exp (x / 4) + 0.36) * Real.exp (-x / 2) := by rw [add_mul, mul_assoc, product]
    _ ≤ _ := scaled
    _ = (0.12 * x * Real.exp (-x / 2)) * x := by ring

private def coarseExponentFee (k : ℕ) : ℚ :=
  (0.0007 + (if k = 3 then 0.086 else 0.027) / ((k : ℚ) / 2 - 1)) / (k : ℚ)

private theorem exp_neg_thirty_seven_fifteenths_le : Real.exp (-(37 / 15 : ℝ)) ≤ 0.086 := by
  have series := Real.sum_le_exp_of_nonneg (by norm_num : 0 ≤ (37 / 15 : ℝ)) 9
  norm_num [Finset.sum_range_succ, Nat.factorial] at series
  rw [Real.exp_neg, inv_eq_one_div]
  calc
    _ ≤ 1 / (500 / 43 : ℝ) := one_div_le_one_div_of_le (by norm_num) (by linarith only [series])
    _ = _ := by norm_num

private theorem exponentFee_le_coarse {u : ℝ} (lower : 14.8 ≤ u) {k : ℕ} (degree : 3 ≤ k) :
    exponentFee u k ≤ (coarseExponentFee k : ℝ) := by
  let start := max (u / (k : ℝ)) (Real.log 2)
  have kLower : (3 : ℝ) ≤ k := by exact_mod_cast degree
  have kPositive : 0 < (k : ℝ) := by linarith
  have startNonneg : 0 ≤ start :=
    (div_nonneg (by linarith : 0 ≤ u) kPositive.le).trans (le_max_left _ _)
  have support : u ≤ start * (k : ℝ) := (div_le_iff₀ kPositive).mp (le_max_left _ _)
  have expHalf : Real.exp (-(59 / 8 : ℝ)) ≤ 0.0007 := by
    have estimate := certified_exp_le (-(59 / 8)) 0.0007 (by decide +kernel) (by decide +kernel)
    norm_num at estimate ⊢
    exact estimate
  have first : Real.exp (-((k : ℝ) / 2) * start) ≤ 0.0007 :=
    (Real.exp_le_exp.mpr (by nlinarith only [support, lower])).trans expHalf
  have second : Real.exp ((1 - (k : ℝ) / 2) * start) ≤ if k = 3 then 0.086 else 0.027 := by
    by_cases cube : k = 3
    · subst k
      rw [ite_eq_left rfl]
      exact (Real.exp_le_exp.mpr (by norm_num at support ⊢; linarith only [support, lower])).trans
        exp_neg_thirty_seven_fifteenths_le
    · rw [ite_eq_right cube]
      have degreeFour : (4 : ℝ) ≤ k := by exact_mod_cast (show 4 ≤ k by omega)
      have expQuarter : Real.exp (-(29 / 8 : ℝ)) ≤ 0.027 := by
        have estimate := certified_exp_le (-(29 / 8)) 0.027 (by decide +kernel) (by decide +kernel)
        norm_num at estimate ⊢
        exact estimate
      have product := mul_nonneg (show 0 ≤ (k : ℝ) / 4 - 1 by linarith) startNonneg
      exact (Real.exp_le_exp.mpr (by nlinarith only [support, lower, product])).trans expQuarter
  have castCoarse : (coarseExponentFee k : ℝ) =
      (0.0007 + (if k = 3 then 0.086 else 0.027) / ((k : ℝ) / 2 - 1)) / (k : ℝ) := by
    by_cases cube : k = 3 <;> push_cast [coarseExponentFee, cube] <;> norm_num
  change (Real.exp (-((k : ℝ) / 2) * start) +
    Real.exp ((1 - (k : ℝ) / 2) * start) / ((k : ℝ) / 2 - 1)) / (k : ℝ) ≤ _
  rw [castCoarse]
  exact div_le_div_of_nonneg_right
    (add_le_add first (div_le_div_of_nonneg_right second (by linarith))) kPositive.le

private theorem exponent_sum_le_coarse {u : ℝ} (lower : 14.8 ≤ u) :
    (∑ j ∈ Finset.range 22, exponentFee u (j + 3)) ≤ 0.0792 := by
  have rational : (∑ j ∈ Finset.range 22, coarseExponentFee (j + 3)) ≤ (0.0792 : ℚ) := by decide +kernel
  have realBound : ((∑ j ∈ Finset.range 22, coarseExponentFee (j + 3) : ℚ) : ℝ) ≤ (0.0792 : ℝ) := by
    have castBound : ((∑ j ∈ Finset.range 22, coarseExponentFee (j + 3) : ℚ) : ℝ) ≤ ((0.0792 : ℚ) : ℝ) :=
      Rat.cast_le.mpr rational
    norm_num at castBound ⊢
    exact castBound
  push_cast at realBound
  exact (Finset.sum_le_sum fun j _ => exponentFee_le_coarse lower (show 3 ≤ j + 3 by omega)).trans realBound

private theorem geometric_tail_le :
    (1 + 2 / (25 / 2 - 1)) * Real.exp (-(25 / 2) * Real.log 2) /
      (25 * (1 - Real.exp (-Real.log 2 / 2))) ≤ 0.001 := by
  have logLower : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have expQuarter : Real.exp (-(1 / 4 : ℝ)) ≤ 4 / 5 := by
    have estimate := certified_exp_le (-(1 / 4)) (4 / 5) (by decide +kernel) (by decide +kernel)
    norm_num at estimate ⊢
    exact estimate
  have ratio := (Real.exp_le_exp.mpr (show -Real.log 2 / 2 ≤ -(1 / 4 : ℝ) by linarith)).trans expQuarter
  have expTail : Real.exp (-(25 / 4 : ℝ)) ≤ 1 / 400 := by
    have estimate := certified_exp_le (-(25 / 4)) (1 / 400) (by decide +kernel) (by decide +kernel)
    norm_num at estimate ⊢
    exact estimate
  have first := (Real.exp_le_exp.mpr (show -(25 / 2 : ℝ) * Real.log 2 ≤ -(25 / 4 : ℝ) by
    linarith)).trans expTail
  apply (div_le_iff₀ (by linarith : 0 < 25 * (1 - Real.exp (-Real.log 2 / 2)))).mpr
  linarith only [ratio, first]

/-- The square and higher-power allowance in the first switched row of R009. -/
def longWindowPrimePowerCap (W : Window) : ℝ :=
  (Real.log (W.right / W.left) + 0.12 * (W.left / 2) * Real.exp (-(W.left / 2) / 2) +
      0.12 * (W.right / 2) * Real.exp (-(W.right / 2) / 2)) / 2 + Real.exp (-W.left / 6)

theorem primePowerFee_le_first_r009_box (W : Window) (lower : 14.8 ≤ W.left)
    (upper : W.left ≤ 15) (rightUpper : W.right ≤ 26) :
    W.primePowerFee ≤ longWindowPrimePowerCap W := by
  have ordered := W.lower.le.trans (W.plateau.trans W.upper.le)
  have leftFee := endpointError_le_r009 (by norm_num : (0.44 : ℝ) ≤ 0.48)
    (show 7.4 ≤ W.left / 2 by linarith) (show W.left / 2 ≤ 13 by linarith)
  have rightFee := endpointError_le_r009 (le_rfl : (0.48 : ℝ) ≤ 0.48)
    (show 7.4 ≤ W.right / 2 by linarith) (show W.right / 2 ≤ 13 by linarith)
  have expLower : (0.081 : ℝ) ≤ Real.exp (-(5 / 2 : ℝ)) := by
    rw [Real.exp_neg, inv_eq_one_div]
    exact (by norm_num : (0.081 : ℝ) ≤ 1 / 12.2).trans
      (one_div_le_one_div_of_le (Real.exp_pos _) exp_five_halves_le)
  have higherFee := expLower.trans (Real.exp_le_exp.mpr (show -(5 / 2 : ℝ) ≤ -W.left / 6 by linarith))
  unfold Window.primePowerFee longWindowPrimePowerCap
  linarith only [leftFee, rightFee, exponent_sum_le_coarse lower, geometric_tail_le, higherFee]

theorem prime_bound_first_r009 (W : Window) [GeneralizedRiemannHypothesis] {q N : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (conductor : 1 < q) (primitive : χ.IsPrimitive)
    (height : ℝ) (cutoffPositive : 0 < N) (cutoff : W.right ≤ Real.log N)
    (lower : 14.8 ≤ W.left) (upper : W.left ≤ 15) (rightUpper : W.right ≤ 26) :
    let zeros := LZeros (LSeam_of conductor primitive)
    ‖W.primeColumn χ N height‖ ≤
      (∑' ρ : zeros.carrier, (zeros.mult ρ : ℝ) * ‖W.transform (ρ.val.im - height)‖) +
        longWindowAreaCap W * Real.exp (-W.left / 2) / (1 - Real.exp (-2 * W.left)) +
        longWindowPrimePowerCap W := by
  have difference := (W.prime_difference χ N height).trans (W.prime_power_fee N (by linarith))
  rw [norm_sub_rev] at difference
  have main := mangoldt_bound_longWindowAreaCap W χ conductor primitive height cutoffPositive cutoff
  calc
    _ = ‖W.mangoldtColumn χ N height + (W.primeColumn χ N height - W.mangoldtColumn χ N height)‖ := by
      congr 1
      ring
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add main
      (difference.trans (primePowerFee_le_first_r009_box W lower upper rightUpper)))

end PrimePowerFee

#print axioms area_le_longWindowAreaCap
#print axioms transform_le_longWindowTransformEnvelope
#print axioms mangoldt_bound_longWindowAreaCap
#print axioms primePowerFee_le_first_r009_box
#print axioms prime_bound_first_r009

end

end ChenSections.MiddleRevised
