import SprintTailSwitchedLogMeasure

namespace UnifiedSievePilot

open Filter Real Set ChenSections ChenSections.MiddleRevised ChenSections.SectionFour
open scoped Topology

noncomputable section

/-- An actual one-sided reciprocal-prime error at a tail logarithmic cutoff. -/
def sprintTailRadialReciprocalFee (cutoff : ℝ) : ℝ :=
  (cutoff / 2) * exp (-cutoff / 2)

theorem sprintTailRadialReciprocalFee_nonneg {cutoff : ℝ} (nonnegative : 0 ≤ cutoff) :
    0 ≤ sprintTailRadialReciprocalFee cutoff := by
  unfold sprintTailRadialReciprocalFee
  positivity

private theorem sprintTailRadial_fee_derivative (cutoff : ℝ) :
    HasDerivAt sprintTailRadialReciprocalFee ((2 - cutoff) / 4 * exp (-cutoff / 2)) cutoff := by
  have exponent := ((hasDerivAt_id' cutoff).fun_neg).div_const (2 : ℝ)
  have exponential := (Real.hasDerivAt_exp (-cutoff / 2)).comp cutoff exponent
  convert ((hasDerivAt_id' cutoff).div_const (2 : ℝ)).fun_mul exponential using 1
  · funext x
    rfl
  · simp only [Function.comp_apply]
    ring

private theorem sprintTailRadial_fee_mul_derivative (cutoff : ℝ) :
    HasDerivAt (fun x => x * sprintTailRadialReciprocalFee x)
      (cutoff * (4 - cutoff) / 4 * exp (-cutoff / 2)) cutoff := by
  convert (hasDerivAt_id' cutoff).fun_mul (sprintTailRadial_fee_derivative cutoff) using 1
  simp only [Function.comp_apply, sprintTailRadialReciprocalFee]
  ring

theorem sprintTailRadialReciprocalFee_antitone : AntitoneOn sprintTailRadialReciprocalFee (Ici 2) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ici _)
  · exact fun x _ => (sprintTailRadial_fee_derivative x).continuousAt.continuousWithinAt
  · exact fun x _ => (sprintTailRadial_fee_derivative x).differentiableAt.differentiableWithinAt
  · intro x inside
    have lower : 2 ≤ x := interior_subset inside
    rw [(sprintTailRadial_fee_derivative x).deriv]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith only [lower]) (exp_pos _).le

theorem sprintTailRadialReciprocalFee_mul_antitone :
    AntitoneOn (fun x => x * sprintTailRadialReciprocalFee x) (Ici 4) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ici _)
  · exact fun x _ => (sprintTailRadial_fee_mul_derivative x).continuousAt.continuousWithinAt
  · exact fun x _ => (sprintTailRadial_fee_mul_derivative x).differentiableAt.differentiableWithinAt
  · intro x inside
    have lower : 4 ≤ x := interior_subset inside
    rw [(sprintTailRadial_fee_mul_derivative x).deriv]
    exact mul_nonpos_of_nonpos_of_nonneg
      (div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (by linarith only [lower]) (by linarith only [lower])) (by norm_num))
      (exp_pos _).le

theorem sprintTailRadial_reciprocal_le [GeneralizedRiemannHypothesis] {cutoff left right : ℝ}
    (cutoffLower : 26 ≤ cutoff) (leftAbove : cutoff ≤ left) (ordered : left ≤ right) :
    reciprocalPrimeMass (exp left) (exp right) ≤ log right - log left + sprintTailRadialReciprocalFee cutoff := by
  have leftLarge := cutoffLower.trans leftAbove
  have actual := sprintTailSwitched_reciprocal_le_high
    ((log_le_iff_le_exp (by norm_num : (0 : ℝ) < 10 ^ 11)).mp
      (sprintTailPrimeCount_logOneHundredBillion_le.trans leftLarge)) (exp_le_exp.mpr ordered)
  have root : sqrt (exp left) = exp (left / 2) := by
    rw [sqrt_eq_rpow, rpow_def_of_pos (exp_pos _), log_exp]
    congr 1
    ring
  simp only [log_exp, root] at actual
  have price : (4 * left + 6) / (8 * π * exp (left / 2)) ≤ sprintTailRadialReciprocalFee left := by
    rw [sprintTailRadialReciprocalFee, show -left / 2 = -(left / 2) by ring, exp_neg, ← div_eq_mul_inv]
    rw [← div_div]
    refine div_le_div_of_nonneg_right ((div_le_iff₀ (by positivity)).mpr ?_) (exp_pos _).le
    have piLower := mul_le_mul_of_nonneg_left (show (3 : ℝ) ≤ π by exact pi_gt_three.le)
      (show 0 ≤ 4 * left by linarith only [leftLarge])
    nlinarith only [piLower, leftLarge]
  have feeOrder := sprintTailRadialReciprocalFee_antitone
    (show cutoff ∈ Ici 2 by exact le_trans (by norm_num) cutoffLower)
    (show left ∈ Ici 2 by exact le_trans (by norm_num) leftLarge) leftAbove
  exact actual.trans (add_le_add le_rfl (price.trans feeOrder))

theorem sprintTailRadial_reciprocalClosed_le [GeneralizedRiemannHypothesis] {cutoff left right : ℝ}
    (cutoffLower : 26 ≤ cutoff) (leftAbove : cutoff < left) (ordered : left ≤ right) :
    sprintTailSwitchedReciprocalMassClosed (exp left) (exp right) ≤
      log right - log left + sprintTailRadialReciprocalFee cutoff := by
  have leftPositive : 0 < left := by linarith only [cutoffLower, leftAbove]
  have expBelow := exp_lt_exp.mpr leftAbove
  have continuous : ContinuousAt (fun x : ℝ =>
      log right - log (log x) + sprintTailRadialReciprocalFee cutoff) (exp left) :=
    (continuousAt_const.sub ((continuousAt_log (by rw [log_exp]; exact leftPositive.ne')).comp
      (continuousAt_log (exp_ne_zero left)))).add continuousAt_const
  have tends := continuous.tendsto.mono_left
    (show 𝓝[<] exp left ≤ 𝓝 (exp left) from nhdsWithin_le_nhds)
  simp only [log_exp] at tends
  apply ge_of_tendsto tends
  filter_upwards [sprintTailSwitched_reciprocalEventuallyEqClosed (exp_pos left) (exp right),
    self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds expBelow)] with x equal xBelow xAbove
  change x < exp left at xBelow
  change exp cutoff < x at xAbove
  have xPositive := (exp_pos cutoff).trans xAbove
  have above : cutoff ≤ log x := (le_log_iff_exp_le xPositive).mpr xAbove.le
  have xRight : log x ≤ right := (log_le_iff_le_exp xPositive).mpr
    (xBelow.le.trans (exp_le_exp.mpr ordered))
  have bound := sprintTailRadial_reciprocal_le cutoffLower above xRight
  rwa [exp_log xPositive, equal] at bound

private theorem sprintTailRadial_expLower {coefficient : ℝ} {power : ℕ}
    (baseBounds : 0 ≤ coefficient ∧ coefficient ≤ exp 1) :
    coefficient ^ power ≤ exp power := by
  have bound := pow_le_pow_left₀ baseBounds.1 baseBounds.2 power
  rwa [← exp_nat_mul, mul_one] at bound

private theorem sprintTailRadial_anchorFee {anchor : ℕ} {lower : ℝ}
    (lowerPositive : 0 < lower) (exponential : lower ≤ exp anchor) :
    sprintTailRadialReciprocalFee (2 * anchor) ≤ anchor / lower := by
  unfold sprintTailRadialReciprocalFee
  rw [show -(2 * (anchor : ℝ)) / 2 = -(anchor : ℝ) by ring, exp_neg,
    show 2 * (anchor : ℝ) / 2 = anchor by ring, ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) lowerPositive exponential

private theorem sprintTailRadial_fee_twentySix : sprintTailRadialReciprocalFee 26 ≤ 0.000065 := by
  have exponential : (200000 : ℝ) ≤ exp (13 : ℕ) := by
    exact (show (200000 : ℝ) ≤ (2.7 : ℝ) ^ (13 : ℕ) by norm_num).trans
      (sprintTailRadial_expLower (by constructor <;> linarith only [exp_one_gt_d9]))
  convert sprintTailRadial_anchorFee (by norm_num : (0 : ℝ) < 200000) exponential using 1 <;> norm_num

private theorem sprintTailRadial_fee_ninety : sprintTailRadialReciprocalFee 90 ≤ 0.000000001 := by
  have exponential : (45 * 10 ^ 9 : ℝ) ≤ exp (45 : ℕ) := by
    exact (show (45 * 10 ^ 9 : ℝ) ≤ (2.7 : ℝ) ^ (45 : ℕ) by norm_num).trans
      (sprintTailRadial_expLower (by constructor <;> linarith only [exp_one_gt_d9]))
  convert sprintTailRadial_anchorFee (by norm_num : (0 : ℝ) < 45 * 10 ^ 9) exponential using 1 <;> norm_num

theorem sprintTailRadial_fee_le_oneThousandth {cutoff : ℝ} (lower : 26 ≤ cutoff) :
    sprintTailRadialReciprocalFee cutoff ≤ 0.001 := by
  have order := sprintTailRadialReciprocalFee_antitone (show (26 : ℝ) ∈ Ici 2 by norm_num)
    (show cutoff ∈ Ici 2 by exact le_trans (by norm_num) lower) lower
  exact order.trans (sprintTailRadial_fee_twentySix.trans (by norm_num))

private theorem sprintTailRadial_fee_scaled_le {length cutoff anchor upper : ℝ}
    (cutoffPositive : 0 < cutoff) (anchorLower : 4 ≤ anchor)
    (cutoffAbove : anchor ≤ cutoff * length) (fee : sprintTailRadialReciprocalFee anchor ≤ upper) :
    length * sprintTailRadialReciprocalFee (cutoff * length) ≤ anchor * upper / cutoff := by
  have order := sprintTailRadialReciprocalFee_mul_antitone
    (show anchor ∈ Ici 4 from anchorLower) (show cutoff * length ∈ Ici 4 from anchorLower.trans cutoffAbove) cutoffAbove
  apply (le_div_iff₀ cutoffPositive).mpr
  calc
    _ = (cutoff * length) * sprintTailRadialReciprocalFee (cutoff * length) := by ring
    _ ≤ _ := order.trans (mul_le_mul_of_nonneg_left fee (by linarith only [anchorLower]))

theorem sprintTailRadial_shortFee_scaled {length : ℝ} (lower : 280 ≤ length) :
    length * sprintTailRadialReciprocalFee (0.093 * length) ≤ 0.054099 := by
  exact (sprintTailRadial_fee_scaled_le (by norm_num : (0 : ℝ) < 0.093)
    (by norm_num : (4 : ℝ) ≤ 26) (by linarith only [lower]) sprintTailRadial_fee_twentySix).trans (by norm_num)

theorem sprintTailRadial_longFee_scaled {length : ℝ} (lower : 280 ≤ length) :
    length * sprintTailRadialReciprocalFee ((31 / 96) * length) ≤ 0.000001305 := by
  exact (sprintTailRadial_fee_scaled_le (by norm_num : (0 : ℝ) < 31 / 96)
    (by norm_num : (4 : ℝ) ≤ 90) (by linarith only [lower]) sprintTailRadial_fee_ninety).trans (by norm_num)

#print axioms sprintTailRadial_reciprocal_le
#print axioms sprintTailRadial_reciprocalClosed_le

end

end UnifiedSievePilot
