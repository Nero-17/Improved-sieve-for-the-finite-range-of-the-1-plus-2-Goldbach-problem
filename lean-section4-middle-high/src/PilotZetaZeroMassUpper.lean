import PilotZetaSmoothing
import PilotPsiSharpLow

namespace ChenSections.PilotZetaSmoothing

open Complex MeasureTheory Filter Topology Set
open Real hiding exp log

noncomputable section

/-- The majorant of the zero count. -/
noncomputable def Nc (t : ℝ) : ℝ :=
  t / (2 * π) * (Real.log t - Real.log (2 * π) - 1) + 2.463 + 0.3 * Real.log t

/-- An antiderivative of `Nc(t)/t²`. -/
noncomputable def P1 (t : ℝ) : ℝ :=
  Real.log t ^ 2 / (4 * π) - (Real.log (2 * π) + 1) / (2 * π) * Real.log t
    - (2.463 + 0.3) * t⁻¹ - 0.3 * (Real.log t * t⁻¹)

/-- `R_T(t)`, an antiderivative of `Nc(t) · 2T/t³` that tends to `0`. -/
noncomputable def Rt (T t : ℝ) : ℝ :=
  2 * T * (-(1 / (2 * π)) * (Real.log t * t⁻¹) + Real.log (2 * π) / (2 * π) * t⁻¹
    - (2.463 / 2 + 0.3 / 4) * t⁻¹ ^ 2 - 0.3 / 2 * (Real.log t * t⁻¹) * t⁻¹)

lemma Nc_pos {t : ℝ} (ht : 1 ≤ t) : 0 < Nc t := by
  have hp := Real.pi_pos
  have hy : 0 < t / (2 * π) := by positivity
  have h1 := Real.one_sub_inv_le_log_of_pos hy
  rw [Real.log_div (by linarith) (by positivity)] at h1
  have h2 : 0 ≤ Real.log t := Real.log_nonneg ht
  have h3 : t / (2 * π) * (Real.log t - Real.log (2 * π) - 1) ≥ -1 := by
    have : t / (2 * π) * (1 - (t / (2 * π))⁻¹) = t / (2 * π) - 1 := by field_simp
    nlinarith
  unfold Nc; linarith

lemma hasDerivAt_P1 {t : ℝ} (ht : 0 < t) : HasDerivAt P1 (Nc t / t ^ 2) t := by
  have hl := Real.hasDerivAt_log ht.ne'
  have hi := hasDerivAt_inv ht.ne'
  have h := ((((hl.pow 2).div_const (4 * π)).sub (hl.const_mul ((Real.log (2 * π) + 1) / (2 * π)))).sub
    (hi.const_mul (2.463 + 0.3))).sub ((hl.mul hi).const_mul 0.3)
  convert h using 1
  · funext y; simp only [P1, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply]
  have ht' : t ≠ 0 := ht.ne'
  unfold Nc
  field_simp
  ring

lemma hasDerivAt_Rt (T : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (Rt T) (Nc t * (2 * T / t ^ 3)) t := by
  have hl := Real.hasDerivAt_log ht.ne'
  have hi := hasDerivAt_inv ht.ne'
  have h := (((((hl.mul hi).const_mul (-(1 / (2 * π)))).add
    (hi.const_mul (Real.log (2 * π) / (2 * π)))).sub ((hi.pow 2).const_mul (2.463 / 2 + 0.3 / 4))).sub
    (((hl.mul hi).mul hi).const_mul (0.3 / 2))).const_mul (2 * T)
  convert h using 1
  · funext y; simp only [Rt, Pi.sub_apply, Pi.add_apply, Pi.mul_apply, Pi.pow_apply]; ring
  simp only [Pi.mul_apply, Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 from rfl, pow_one]
  have ht' : t ≠ 0 := ht.ne'
  unfold Nc
  field_simp
  ring

lemma tendsto_Rt (T : ℝ) : Tendsto (Rt T) atTop (𝓝 0) := by
  have hL : Tendsto (fun t : ℝ => Real.log t * t⁻¹) atTop (𝓝 0) := by
    have := tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    refine this.congr fun t => ?_
    simp [div_eq_mul_inv]
  have hI : Tendsto (fun t : ℝ => t⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have h := ((((hL.const_mul (-(1 / (2 * π)))).add (hI.const_mul (Real.log (2 * π) / (2 * π)))).sub
    ((hI.pow 2).const_mul (2.463 / 2 + 0.3 / 4))).sub ((hL.mul hI).const_mul (0.3 / 2))).const_mul
    (2 * T)
  simp only [mul_zero, add_zero, sub_zero, zero_add, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow] at h
  refine h.congr fun t => ?_
  simp only [Rt]; ring

/-- `∫ₐᵇ c/t² = c(1/a − 1/b)`. -/
lemma integral_div_sq {a b : ℝ} (c : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    ∫ t in a..b, c / t ^ 2 = c * (1 / a - 1 / b) := by
  have hd : ∀ x ∈ uIcc a b, HasDerivAt (fun t => -c * t⁻¹) (c / x ^ 2) x := by
    intro x hx
    rw [uIcc_of_le hab] at hx
    have hx0 : x ≠ 0 := by linarith [hx.1]
    convert (hasDerivAt_inv hx0).const_mul (-c) using 1
    field_simp
  have hc : ContinuousOn (fun t : ℝ => c / t ^ 2) (uIcc a b) := by
    refine continuousOn_const.div (continuousOn_pow 2) fun x hx => ?_
    rw [uIcc_of_le hab] at hx
    have : 0 < x := by linarith [hx.1]
    exact (pow_pos this 2).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
  field_simp
  ring

/-- `m · 2T/t³` has the antiderivative `−mT/t²`. -/
lemma hasDerivAt_cube (m T : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ => -(m * T) * (s ^ 2)⁻¹) (m * (2 * T / t ^ 3)) t := by
  have h := ((hasDerivAt_pow 2 t).inv (by positivity)).const_mul (-(m * T))
  convert h using 1
  field_simp
  ring

lemma tendsto_cube (m T : ℝ) : Tendsto (fun s : ℝ => -(m * T) * (s ^ 2)⁻¹) atTop (𝓝 0) := by
  have := (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (n := 2) two_ne_zero)).const_mul
    (-(m * T))
  simpa using this

/-- Absolute ordinate of the canonical ξ zero, counted with the multiplicity of its index. -/
def xiOrdinate (index : RiemannXiZerosIndex) : ℝ := |(riemannXiZeros index).im|

def xiCountIndicator (height : ℝ) (index : RiemannXiZerosIndex) : ℝ :=
  if 0 < xiOrdinate index ∧ xiOrdinate index ≤ height then 1 else 0

def xiAbsoluteCount (height : ℝ) : ℝ := ∑' index, xiCountIndicator height index

private theorem xiNormSq [GeneralizedRiemannHypothesis] (index : RiemannXiZerosIndex) :
    ‖riemannXiZeros index‖ ^ 2 = 1 / 4 + xiOrdinate index ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, XiHadamardBridge.xi_zero_on_critical_line index,
    xiOrdinate, sq_abs]
  ring

theorem xiCountIndicator_summable [GeneralizedRiemannHypothesis] {height : ℝ}
    (heightNonnegative : 0 ≤ height) : Summable (xiCountIndicator height) := by
  have inverseSum := (XiHadamardBridge.xi_zero_mass).summable.mul_left (1 / 4 + height ^ 2)
  refine Summable.of_nonneg_of_le (fun index => by unfold xiCountIndicator; split_ifs <;> norm_num)
    (fun index => ?_) inverseSum
  unfold xiCountIndicator
  split_ifs with membership
  · have normPositive : 0 < ‖riemannXiZeros index‖ := norm_pos_iff.mpr (riemannXiZeros_ne_zero index)
    rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos normPositive 2), one_mul, xiNormSq]
    exact add_le_add_right (pow_le_pow_left₀ membership.1.le membership.2 2) _
  · positivity

private def finiteKernel (index : RiemannXiZerosIndex) : ℝ → ℝ :=
  if 0 < xiOrdinate index then (Ioi (xiOrdinate index)).indicator (fun t => 1 / t ^ 2) else 0

private def tailKernel (T : ℝ) (index : RiemannXiZerosIndex) : ℝ → ℝ :=
  if 0 < xiOrdinate index then (Ioi (xiOrdinate index)).indicator (fun t => 2 * T / t ^ 3) else 0

private theorem finiteKernel_nonneg (index : RiemannXiZerosIndex) (t : ℝ) :
    0 ≤ finiteKernel index t := by
  unfold finiteKernel
  split_ifs
  · exact indicator_nonneg (fun _ _ => by positivity) t
  · exact le_rfl

private theorem tailKernel_nonneg {T : ℝ} (TNonnegative : 0 ≤ T) (index : RiemannXiZerosIndex)
    {t : ℝ} (tNonnegative : 0 ≤ t) : 0 ≤ tailKernel T index t := by
  unfold tailKernel
  split_ifs
  · exact indicator_nonneg (fun value membership => by
      have : 0 ≤ value := (abs_nonneg _).trans membership.out.le
      positivity) t
  · exact le_rfl

private theorem finiteKernel_le (index : RiemannXiZerosIndex) (t : ℝ) :
    finiteKernel index t ≤ xiCountIndicator t index / t ^ 2 := by
  unfold finiteKernel xiCountIndicator
  by_cases positive : 0 < xiOrdinate index
  · rw [if_pos positive]
    by_cases below : xiOrdinate index < t
    · rw [indicator_of_mem (show t ∈ Ioi (xiOrdinate index) from below),
        if_pos ⟨positive, below.le⟩]
    · rw [indicator_of_notMem (show t ∉ Ioi (xiOrdinate index) from below)]
      split_ifs <;> positivity
  · simp [positive]

private theorem tailKernel_le {T : ℝ} (TNonnegative : 0 ≤ T) (index : RiemannXiZerosIndex)
    {t : ℝ} (tNonnegative : 0 ≤ t) :
    tailKernel T index t ≤ xiCountIndicator t index * (2 * T / t ^ 3) := by
  unfold tailKernel xiCountIndicator
  by_cases positive : 0 < xiOrdinate index
  · rw [if_pos positive]
    by_cases below : xiOrdinate index < t
    · rw [indicator_of_mem (show t ∈ Ioi (xiOrdinate index) from below),
        if_pos ⟨positive, below.le⟩, one_mul]
    · rw [indicator_of_notMem (show t ∉ Ioi (xiOrdinate index) from below)]
      split_ifs <;> positivity
  · simp [positive]

private theorem finiteKernel_integral {T : ℝ} (index : RiemannXiZerosIndex) :
    (∫ t in Ioc 100 T, finiteKernel index t) =
      if 0 < xiOrdinate index then
        if max 100 (xiOrdinate index) < T then 1 / max 100 (xiOrdinate index) - 1 / T else 0
      else 0 := by
  unfold finiteKernel
  by_cases positive : 0 < xiOrdinate index
  · rw [if_pos positive, if_pos positive, setIntegral_indicator measurableSet_Ioi, Ioc_inter_Ioi]
    by_cases below : max 100 (xiOrdinate index) < T
    · rw [if_pos below, ← intervalIntegral.integral_of_le below.le,
        integral_div_sq 1 ((by norm_num : (0 : ℝ) < 100).trans_le (le_max_left _ _)) below.le, one_mul]
    · rw [if_neg below, Ioc_eq_empty below, Measure.restrict_empty, integral_zero_measure]
  · simp [positive]

private theorem tailKernel_integral {T : ℝ} (TPositive : 0 < T) (index : RiemannXiZerosIndex) :
    (∫ t in Ioi T, tailKernel T index t) =
      if 0 < xiOrdinate index then T / max T (xiOrdinate index) ^ 2 else 0 := by
  unfold tailKernel
  by_cases positive : 0 < xiOrdinate index
  · rw [if_pos positive, if_pos positive, setIntegral_indicator measurableSet_Ioi, Ioi_inter_Ioi]
    have maxPositive : 0 < max T (xiOrdinate index) := TPositive.trans_le (le_max_left _ _)
    have derivative : ∀ t ∈ Ici (max T (xiOrdinate index)),
        HasDerivAt (fun s : ℝ => -(1 * T) * (s ^ 2)⁻¹) (2 * T / t ^ 3) t := by
      intro t membership
      simpa only [one_mul] using hasDerivAt_cube 1 T (maxPositive.trans_le membership.out)
    rw [integral_Ioi_of_hasDerivAt_of_nonneg' derivative
      (fun t membership => by have := maxPositive.trans membership.out; positivity) (tendsto_cube 1 T)]
    ring
  · simp [positive]

private theorem P1_one_hundred_lower : -0.5 ≤ P1 100 := by
  have logLower : 4.5 ≤ Real.log (100 : ℝ) := by
    have ratio := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 25 / 16)
    rw [show (100 : ℝ) = 2^6 * (25 / 16) by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow]
    norm_num at ratio ⊢
    linarith [Real.log_two_gt_d9]
  have logUpper : Real.log (100 : ℝ) ≤ 4.9 := by
    have larger := Real.log_le_log (by norm_num : (0 : ℝ) < 100)
      (by norm_num : (100 : ℝ) ≤ 2^7)
    rw [Real.log_pow] at larger
    norm_num at larger
    linarith [Real.log_two_lt_d9]
  have offsetUpper := Schoenfeld.log_two_pi_bounds_pilot.2.le
  have factor : 0 ≤ (Real.log (100 : ℝ) - 4.5) *
      (Real.log (100 : ℝ) + 4.5 - 2 * (Real.log (2 * π) + 1)) :=
    mul_nonneg (by linarith only [logLower]) (by linarith only [logLower, offsetUpper])
  have quadratic : -5.535 ≤ Real.log (100 : ℝ) ^ 2 -
      2 * (Real.log (2 * π) + 1) * Real.log (100 : ℝ) := by
    nlinarith only [factor, offsetUpper]
  have quotient : -0.45 ≤ (Real.log (100 : ℝ) ^ 2 -
      2 * (Real.log (2 * π) + 1) * Real.log (100 : ℝ)) / (4 * π) := by
    apply (le_div_iff₀ (by positivity : 0 < 4 * π)).mpr
    linarith only [quadratic, Real.pi_gt_d4]
  have identity : P1 100 = (Real.log (100 : ℝ) ^ 2 -
      2 * (Real.log (2 * π) + 1) * Real.log (100 : ℝ)) / (4 * π) -
      (2.763 + 0.3 * Real.log (100 : ℝ)) / 100 := by unfold P1; ring
  rw [identity]
  linarith only [quotient, logUpper]

private theorem zero_term_le_integrals [GeneralizedRiemannHypothesis] {T : ℝ} (cutoff : 100 ≤ T)
    (index : RiemannXiZerosIndex) :
    min (1 / ‖riemannXiZeros index‖) (T / ‖riemannXiZeros index‖ ^ 2) ≤
      (∫ t in Ioc 100 T, finiteKernel index t) + (∫ t in Ioi T, tailKernel T index t) +
        25 / ‖riemannXiZeros index‖ ^ 2 := by
  have TPositive : 0 < T := by linarith
  have normPositive : 0 < ‖riemannXiZeros index‖ := norm_pos_iff.mpr (riemannXiZeros_ne_zero index)
  have squaredPositive : 0 < ‖riemannXiZeros index‖ ^ 2 := pow_pos normPositive 2
  have ordinateLeNorm : xiOrdinate index ≤ ‖riemannXiZeros index‖ :=
    Complex.abs_im_le_norm (riemannXiZeros index)
  rw [finiteKernel_integral, tailKernel_integral TPositive]
  by_cases ordinatePositive : 0 < xiOrdinate index
  · rw [if_pos ordinatePositive, if_pos ordinatePositive]
    by_cases small : xiOrdinate index ≤ 100
    · rw [max_eq_left small, max_eq_left (small.trans cutoff)]
      have integralIdentity : (if (100 : ℝ) < T then 1 / 100 - 1 / T else 0) + T / T ^ 2 = 1 / 100 := by
        by_cases strict : (100 : ℝ) < T
        · rw [if_pos strict]
          field_simp [TPositive.ne']
          ring
        · have equal : T = 100 := le_antisymm (le_of_not_gt strict) cutoff
          norm_num [equal]
      rw [integralIdentity]
      refine (min_le_left _ _).trans ?_
      apply le_of_mul_le_mul_right ?_ squaredPositive
      have lhs : (1 / ‖riemannXiZeros index‖) * ‖riemannXiZeros index‖ ^ 2 =
          ‖riemannXiZeros index‖ := by field_simp [normPositive.ne']
      have rhs : (1 / 100 + 25 / ‖riemannXiZeros index‖ ^ 2) * ‖riemannXiZeros index‖ ^ 2 =
          ‖riemannXiZeros index‖ ^ 2 / 100 + 25 := by
        field_simp [normPositive.ne']
        <;> ring
      rw [lhs, rhs]
      nlinarith only [sq_nonneg (‖riemannXiZeros index‖ - 50)]
    · have large : 100 ≤ xiOrdinate index := le_of_lt (lt_of_not_ge small)
      rw [max_eq_right large]
      by_cases strictlyBelow : xiOrdinate index < T
      · rw [if_pos strictlyBelow, max_eq_left strictlyBelow.le]
        have integralIdentity : 1 / xiOrdinate index - 1 / T + T / T ^ 2 = 1 / xiOrdinate index := by
          field_simp [TPositive.ne']
          ring
        rw [integralIdentity]
        exact (min_le_left _ _).trans ((one_div_le_one_div_of_le ordinatePositive ordinateLeNorm).trans
          (le_add_of_nonneg_right (by positivity)))
      · have above : T ≤ xiOrdinate index := le_of_not_gt strictlyBelow
        rw [if_neg strictlyBelow, max_eq_right above, zero_add]
        have quotient := div_le_div_of_nonneg_left TPositive.le (pow_pos ordinatePositive 2)
          (pow_le_pow_left₀ ordinatePositive.le ordinateLeNorm 2)
        exact (min_le_right _ _).trans (quotient.trans (le_add_of_nonneg_right (by positivity)))
  · have zeroOrdinate : xiOrdinate index = 0 :=
      le_antisymm (le_of_not_gt ordinatePositive) (abs_nonneg _)
    rw [if_neg ordinatePositive, if_neg ordinatePositive, zero_add, zero_add]
    have normUpper : ‖riemannXiZeros index‖ ≤ 25 := by
      have squared := xiNormSq index
      rw [zeroOrdinate] at squared
      nlinarith only [squared, sq_nonneg (‖riemannXiZeros index‖ - 1)]
    refine (min_le_left _ _).trans ?_
    apply (div_le_div_iff₀ normPositive squaredPositive).mpr
    nlinarith only [mul_le_mul_of_nonneg_right normUpper normPositive.le]

private theorem finiteKernel_integral_le [GeneralizedRiemannHypothesis] {T : ℝ}
    (cutoff : 100 ≤ T) (index : RiemannXiZerosIndex) :
    (∫ t in Ioc 100 T, finiteKernel index t) ≤
      (1 / 4 + T ^ 2) * (‖riemannXiZeros index‖ ^ 2)⁻¹ := by
  have TPositive : 0 < T := by linarith
  have normPositive : 0 < ‖riemannXiZeros index‖ := norm_pos_iff.mpr (riemannXiZeros_ne_zero index)
  rw [finiteKernel_integral]
  by_cases ordinatePositive : 0 < xiOrdinate index
  · rw [if_pos ordinatePositive]
    by_cases below : max 100 (xiOrdinate index) < T
    · rw [if_pos below]
      have aboveOne : (1 : ℝ) ≤ max 100 (xiOrdinate index) :=
        (by norm_num : (1 : ℝ) ≤ 100).trans (le_max_left _ _)
      have inverseUpper : 1 / max 100 (xiOrdinate index) ≤ 1 := by
        simpa only [div_one] using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) aboveOne
      have ordinateBelow := (le_max_right 100 (xiOrdinate index)).trans below.le
      calc
        1 / max 100 (xiOrdinate index) - 1 / T ≤ 1 :=
          sub_le_self _ (one_div_nonneg.mpr TPositive.le) |>.trans inverseUpper
        _ ≤ (1 / 4 + T ^ 2) * (‖riemannXiZeros index‖ ^ 2)⁻¹ := by
          rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos normPositive 2), one_mul, xiNormSq]
          exact add_le_add_right (pow_le_pow_left₀ ordinatePositive.le ordinateBelow 2) _
    · rw [if_neg below]
      positivity
  · rw [if_neg ordinatePositive]
    positivity

private theorem tailKernel_integral_le [GeneralizedRiemannHypothesis] {T : ℝ}
    (cutoff : 100 ≤ T) (index : RiemannXiZerosIndex) :
    (∫ t in Ioi T, tailKernel T index t) ≤ (2 * T) * (‖riemannXiZeros index‖ ^ 2)⁻¹ := by
  have TPositive : 0 < T := by linarith
  have normPositive : 0 < ‖riemannXiZeros index‖ := norm_pos_iff.mpr (riemannXiZeros_ne_zero index)
  rw [tailKernel_integral TPositive]
  by_cases ordinatePositive : 0 < xiOrdinate index
  · rw [if_pos ordinatePositive, ← div_eq_mul_inv]
    have maxPositive : 0 < max T (xiOrdinate index) := TPositive.trans_le (le_max_left _ _)
    have normSquaredLe : ‖riemannXiZeros index‖ ^ 2 ≤ 2 * max T (xiOrdinate index) ^ 2 := by
      rw [xiNormSq]
      have heightSquared := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100)
        (cutoff.trans (le_max_left T (xiOrdinate index))) 2
      have ordinateSquared := pow_le_pow_left₀ ordinatePositive.le (le_max_right T _) 2
      linarith only [heightSquared, ordinateSquared]
    apply (div_le_div_iff₀ (pow_pos maxPositive 2) (pow_pos normPositive 2)).mpr
    linarith only [mul_le_mul_of_nonneg_left normSquaredLe TPositive.le]
  · rw [if_neg ordinatePositive]
    positivity

private theorem finiteKernel_integrable {T : ℝ} (index : RiemannXiZerosIndex) :
    Integrable (finiteKernel index) (volume.restrict (Ioc 100 T)) := by
  unfold finiteKernel
  split_ifs
  · refine Integrable.indicator ?_ measurableSet_Ioi
    refine (ContinuousOn.integrableOn_Icc ?_).mono_set Ioc_subset_Icc_self
    refine continuousOn_const.div (continuousOn_pow 2) ?_
    intro x hx
    exact (pow_pos (by linarith [hx.1] : 0 < x) 2).ne'
  · exact integrable_zero _ _ _

private theorem tailKernel_integrable {T : ℝ} (TPositive : 0 < T) (index : RiemannXiZerosIndex) :
    Integrable (tailKernel T index) (volume.restrict (Ioi T)) := by
  unfold tailKernel
  split_ifs
  · refine Integrable.indicator ?_ measurableSet_Ioi
    refine integrableOn_Ioi_deriv_of_nonneg' (fun t membership => ?_)
      (fun t membership => ?_) (tendsto_cube 1 T)
    · simpa only [one_mul] using hasDerivAt_cube 1 T (TPositive.trans_le membership.out)
    · have := TPositive.trans membership.out
      positivity
  · exact integrable_zero _ _ _

/-- Total zero-mass bound from the two-sided canonical count above height 100. -/
theorem xiWindowZeroMass_upper_of_count [GeneralizedRiemannHypothesis]
    (countUpper : ∀ t : ℝ, 100 ≤ t → xiAbsoluteCount t ≤ 2 * Nc t)
    {T : ℝ} (cutoff : 100 ≤ T) :
    xiWindowZeroMass T ≤ 2 * (Real.log T ^ 2 / (4 * π) +
      (1 - Real.log (2 * π)) / (2 * π) * Real.log T + 0.65) := by
  have TPositive : 0 < T := by linarith
  have inverseMass := XiHadamardBridge.xi_zero_mass
  have finiteIntegralNonneg (index : RiemannXiZerosIndex) :
      0 ≤ ∫ t in Ioc 100 T, finiteKernel index t :=
    integral_nonneg (finiteKernel_nonneg index)
  have tailIntegralNonneg (index : RiemannXiZerosIndex) :
      0 ≤ ∫ t in Ioi T, tailKernel T index t :=
    setIntegral_nonneg measurableSet_Ioi fun t membership =>
      tailKernel_nonneg TPositive.le index (TPositive.le.trans membership.out.le)
  have finiteSummable : Summable fun index => ∫ t in Ioc 100 T, finiteKernel index t :=
    Summable.of_nonneg_of_le finiteIntegralNonneg (finiteKernel_integral_le cutoff)
      (inverseMass.summable.mul_left (1 / 4 + T ^ 2))
  have tailSummable : Summable fun index => ∫ t in Ioi T, tailKernel T index t :=
    Summable.of_nonneg_of_le tailIntegralNonneg (tailKernel_integral_le cutoff)
      (inverseMass.summable.mul_left (2 * T))
  have finiteNormSummable : Summable fun index => ∫ t in Ioc 100 T, ‖finiteKernel index t‖ := by
    refine finiteSummable.congr fun index => ?_
    exact integral_congr_ae (ae_of_all _ fun t => (Real.norm_of_nonneg (finiteKernel_nonneg index t)).symm)
  have tailNormSummable : Summable fun index => ∫ t in Ioi T, ‖tailKernel T index t‖ := by
    refine tailSummable.congr fun index => ?_
    refine setIntegral_congr_fun measurableSet_Ioi fun t membership => ?_
    exact (Real.norm_of_nonneg (tailKernel_nonneg TPositive.le index
      (TPositive.le.trans membership.out.le))).symm
  have finiteExchange := integral_tsum_of_summable_integral_norm
    (fun index => finiteKernel_integrable (T := T) index) finiteNormSummable
  have tailExchange := integral_tsum_of_summable_integral_norm
    (tailKernel_integrable TPositive) tailNormSummable
  have correctionSummable : Summable (fun index : RiemannXiZerosIndex => 25 / ‖riemannXiZeros index‖ ^ 2) := by
    simpa only [div_eq_mul_inv] using inverseMass.summable.mul_left (25 : ℝ)
  have combined :
      xiWindowZeroMass T ≤
        (∫ t in Ioc 100 T, ∑' index, finiteKernel index t) +
        (∫ t in Ioi T, ∑' index, tailKernel T index t) +
          25 * (2 + Real.eulerMascheroniConstant - Real.log (4 * Real.pi)) := by
    unfold xiWindowZeroMass
    refine (Summable.tsum_le_tsum (zero_term_le_integrals cutoff)
      (xiWindowZeroMass_summable TPositive.le)
      ((finiteSummable.add tailSummable).add correctionSummable)).trans_eq ?_
    rw [(finiteSummable.add tailSummable).tsum_add correctionSummable, finiteSummable.tsum_add tailSummable]
    rw [finiteExchange, tailExchange]
    simp_rw [div_eq_mul_inv]
    rw [tsum_mul_left, inverseMass.tsum_eq]
  have finiteBound : (∫ t in Ioc 100 T, ∑' index, finiteKernel index t) ≤ 2 * (P1 T - P1 100) := by
    have comparatorIntegrable : IntegrableOn (fun t => Nc t / t ^ 2) (Ioc 100 T) := by
      refine (ContinuousOn.integrableOn_Icc ?_).mono_set Ioc_subset_Icc_self
      intro t membership
      have positive : 0 < t := by linarith [membership.1]
      have nonzero : t ≠ 0 := positive.ne'
      have sqNonzero : t ^ 2 ≠ 0 := pow_ne_zero 2 nonzero
      unfold Nc
      apply ContinuousAt.continuousWithinAt
      fun_prop (disch := assumption)
    have integralValue : (∫ t in Ioc 100 T, Nc t / t ^ 2) = P1 T - P1 100 := by
      rw [← intervalIntegral.integral_of_le cutoff]
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t membership => ?_) ?_
      · rw [uIcc_of_le cutoff] at membership
        exact hasDerivAt_P1 (by linarith [membership.1])
      · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le cutoff).mpr comparatorIntegrable
    calc
      _ ≤ ∫ t in Ioc 100 T, 2 * (Nc t / t ^ 2) := by
        refine integral_mono_of_nonneg (ae_of_all _ fun t => tsum_nonneg (finiteKernel_nonneg · t))
          (comparatorIntegrable.const_mul 2) ?_
        refine (ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun t membership => ?_)
        have countSummable := xiCountIndicator_summable (height := t) (by linarith [membership.1])
        have comparatorSummable := countSummable.div_const (t ^ 2)
        calc
          (∑' index, finiteKernel index t) ≤ ∑' index, xiCountIndicator t index / t ^ 2 :=
            (Summable.of_nonneg_of_le (finiteKernel_nonneg · t) (finiteKernel_le · t)
              comparatorSummable).tsum_le_tsum (finiteKernel_le · t) comparatorSummable
          _ = xiAbsoluteCount t / t ^ 2 := by rw [tsum_div_const, xiAbsoluteCount]
          _ ≤ (2 * Nc t) / t ^ 2 :=
            div_le_div_of_nonneg_right (countUpper t membership.1.le) (sq_nonneg _)
          _ = _ := by ring
      _ = _ := by rw [integral_const_mul, integralValue]
  have tailBound : (∫ t in Ioi T, ∑' index, tailKernel T index t) ≤ -2 * Rt T T := by
    have derivative : ∀ t ∈ Ici T, HasDerivAt (Rt T) (Nc t * (2 * T / t ^ 3)) t :=
      fun _ membership => hasDerivAt_Rt T (TPositive.trans_le membership.out)
    have nonnegative : ∀ t ∈ Ioi T, 0 ≤ Nc t * (2 * T / t ^ 3) := fun t membership => by
      have tPositive := TPositive.trans membership.out
      exact mul_nonneg (Nc_pos (by linarith [membership.out])).le (by positivity)
    have comparatorIntegrable := integrableOn_Ioi_deriv_of_nonneg' derivative nonnegative (tendsto_Rt T)
    have integralValue := integral_Ioi_of_hasDerivAt_of_nonneg' derivative nonnegative (tendsto_Rt T)
    calc
      _ ≤ ∫ t in Ioi T, 2 * (Nc t * (2 * T / t ^ 3)) := by
        refine integral_mono_of_nonneg ?_ (comparatorIntegrable.const_mul 2) ?_
        · refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun t membership => ?_)
          exact tsum_nonneg fun index => tailKernel_nonneg TPositive.le index
            (TPositive.le.trans membership.out.le)
        refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun t membership => ?_)
        have tNonnegative := TPositive.le.trans membership.out.le
        have countSummable := xiCountIndicator_summable tNonnegative
        have comparatorSummable := countSummable.mul_right (2 * T / t ^ 3)
        have pointwise := fun index => tailKernel_le TPositive.le index tNonnegative
        calc
          (∑' index, tailKernel T index t) ≤ ∑' index, xiCountIndicator t index * (2 * T / t ^ 3) :=
            (Summable.of_nonneg_of_le (fun index => tailKernel_nonneg TPositive.le index tNonnegative)
              pointwise comparatorSummable).tsum_le_tsum pointwise comparatorSummable
          _ = xiAbsoluteCount t * (2 * T / t ^ 3) := by rw [tsum_mul_right, xiAbsoluteCount]
          _ ≤ (2 * Nc t) * (2 * T / t ^ 3) :=
            mul_le_mul_of_nonneg_right (countUpper t (cutoff.trans membership.out.le)) (by positivity)
          _ = _ := by ring
      _ = _ := by rw [integral_const_mul, integralValue]; ring
  have primitiveIdentity : P1 T - Rt T T =
      Real.log T ^ 2 / (4 * π) + (1 - Real.log (2 * π)) / (2 * π) * Real.log T -
        Real.log (2 * π) / π - 0.15 / T := by
    unfold P1 Rt
    field_simp [TPositive.ne', Real.pi_ne_zero]
    <;> ring
  have logRatio : 0.58 ≤ Real.log (2 * π) / π := by
    rw [le_div_iff₀ Real.pi_pos]
    linarith [Schoenfeld.log_two_pi_bounds_pilot.1, Real.pi_lt_d4]
  have inverseCharge : 0 ≤ (0.15 : ℝ) / T := by positivity
  have totalMassBound := IntegratedZetaBounds.zeta_hadamard_mass_numeric
  linarith only [combined, finiteBound, tailBound, primitiveIdentity, logRatio, inverseCharge,
    P1_one_hundred_lower, totalMassBound]

#print axioms xiWindowZeroMass_upper_of_count

end

end ChenSections.PilotZetaSmoothing
