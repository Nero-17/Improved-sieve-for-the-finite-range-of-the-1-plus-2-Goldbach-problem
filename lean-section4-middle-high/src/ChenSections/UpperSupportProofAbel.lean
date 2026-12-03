import ChenSections.UpperSupportProofSlopes
import ChenSections.UpperSupportProofProduct

namespace ChenSections.UpperSupportProof

noncomputable section
open MeasureTheory

def kernel (x : ℝ) : ℝ := 1/(x*Real.log x)
def kernelD (x : ℝ) : ℝ := -(1+1/Real.log x)/(x^2*Real.log x)
def kernelDD (x : ℝ) : ℝ := (2+3/Real.log x+2/(Real.log x)^2)/(x^3*Real.log x)

theorem kernel_deriv (x : ℝ) (hx : 1 < x) : HasDerivAt kernel (kernelD x) x := by
  have hx0 : x ≠ 0 := by linarith
  have hl := (Real.log_pos hx).ne'
  have h := (hasDerivAt_const x (1:ℝ)).div
    ((hasDerivAt_id x).mul (Real.hasDerivAt_log hx0)) (mul_ne_zero hx0 hl)
  convert h using 1
  · rfl
  · simp [kernelD, div_eq_mul_inv]
    try field_simp [hx0,hl]

theorem kernelD_deriv (x : ℝ) (hx : 1 < x) : HasDerivAt kernelD (kernelDD x) x := by
  have hx0 : x ≠ 0 := by linarith
  have hlog := Real.hasDerivAt_log hx0
  have hl := (Real.log_pos hx).ne'
  have hnum := ((hasDerivAt_const x (1:ℝ)).add ((hasDerivAt_const x (1:ℝ)).div hlog hl)).neg
  have hden := ((hasDerivAt_id x).pow 2).mul hlog
  have h := hnum.div hden (mul_ne_zero (pow_ne_zero 2 hx0) hl)
  convert h using 1
  · rfl
  · simp [kernelDD, div_eq_mul_inv]
    try field_simp [hx0,hl]
    ring

theorem kernelDD_cont (a b : ℝ) (ha : 1 < a) : ContinuousOn kernelDD (Set.Icc a b) := by
  intro x hx
  have hx' := ha.trans_le hx.1
  have hpos := Real.log_pos hx'
  apply ContinuousAt.continuousWithinAt
  unfold kernelDD
  fun_prop (disch := positivity)

private theorem ramp_integral_above (u v n : ℝ) (hu : 1 < u) (huv : u ≤ v) (hnu : n ≤ u) :
    (∫ t in u..v, kernelDD t * max (t-n) 0) =
      (kernelD v*(v-n)-kernel v) - (kernelD u*(u-n)-kernel u) := by
  have hd (t : ℝ) (ht : t ∈ Set.Icc u v) :
      HasDerivAt (fun w => kernelD w*(w-n)-kernel w) (kernelDD t*(t-n)) t := by
    have ht' := hu.trans_le ht.1
    convert ((kernelD_deriv t ht').mul ((hasDerivAt_id t).sub_const n)).sub
      (kernel_deriv t ht') using 1
    · ext w
      simp
    · simp
  calc
    _ = ∫ t in u..v, kernelDD t*(t-n) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le huv] at ht
      change kernelDD t * max (t-n) 0 = kernelDD t * (t-n)
      rw [max_eq_left (sub_nonneg.mpr (hnu.trans ht.1))]
    _ = _ := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le huv
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => hd t ⟨ht.1.le,ht.2.le⟩)
      (((kernelDD_cont u v hu).mul (continuousOn_id.sub continuousOn_const)).intervalIntegrable_of_Icc huv)

private theorem single_ramp (u v n : ℝ) (hu : 1 < u) (huv : u ≤ v) (hnv : n < v) :
    (if u ≤ n then kernel n else 0) =
      kernel v - kernelD v * max (v-n) 0 -
      ((if n < u then kernel u else 0) - kernelD u * max (u-n) 0) +
      ∫ t in u..v, kernelDD t * max (t-n) 0 := by
  rw [max_eq_left (sub_nonneg.mpr hnv.le)]
  by_cases hn : n < u
  · rw [ite_eq_right (not_le.mpr hn), ite_eq_left hn, max_eq_left (sub_nonneg.mpr hn.le),
      ramp_integral_above u v n hu huv hn.le]
    ring
  · have hun : u ≤ n := le_of_not_gt hn
    have hramp : Continuous (fun t : ℝ => max (t-n) 0) := by fun_prop
    have hci (a b : ℝ) (ha : 1 < a) (hab : a ≤ b) :
        IntervalIntegrable (fun t => kernelDD t * max (t-n) 0) volume a b :=
      ((kernelDD_cont a b ha).mul hramp.continuousOn).intervalIntegrable_of_Icc hab
    have hz : (∫ t in u..n, kernelDD t * max (t-n) 0) = 0 := by
      rw [← intervalIntegral.integral_zero (a:=u) (b:=n) (μ:=volume) (E:=ℝ)]
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le hun] at ht
      simp [max_eq_right (sub_nonpos.mpr ht.2)]
    rw [ite_eq_left hun, ite_eq_right hn, max_eq_right (sub_nonpos.mpr hun),
      ← intervalIntegral.integral_add_adjacent_intervals (hci u n hu hun)
        (hci n v (hu.trans_le hun) hnv.le), hz,
      ramp_integral_above n v n (hu.trans_le hun) hnv.le le_rfl]
    ring

theorem integratedPsi_cont (u v : ℝ) : ContinuousOn integratedPsi (Set.Icc u v) := by
  apply ContinuousOn.congr (f := fun x : ℝ => ∑ n ∈ Finset.range ⌈v⌉₊,
    max (x-(n:ℝ)) 0 * ArithmeticFunction.vonMangoldt n)
  · fun_prop
  · intro x hx
    exact integratedPsi_as_ramps x v hx.2

private theorem ramp_integral_sum (u v : ℝ) (hu : 1 < u) (huv : u ≤ v) :
    (∫ t in u..v, kernelDD t * integratedPsi t) =
    ∑ n ∈ Finset.range ⌈v⌉₊, (∫ t in u..v, kernelDD t * max (t-(n:ℝ)) 0) *
      ArithmeticFunction.vonMangoldt n := by
  calc
    _ = ∫ t in u..v, ∑ n ∈ Finset.range ⌈v⌉₊,
        (kernelDD t * max (t-(n:ℝ)) 0) * ArithmeticFunction.vonMangoldt n := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le huv] at ht
      dsimp only
      rw [integratedPsi_as_ramps t v ht.2, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intros
      ring
    _ = _ := by
      rw [intervalIntegral.integral_finsetSum]
      · apply Finset.sum_congr rfl
        intro n _
        exact intervalIntegral.integral_mul_const _ _
      · intro n _
        apply ContinuousOn.intervalIntegrable_of_Icc huv
        have hramp : Continuous (fun t : ℝ => max (t-(n:ℝ)) 0) := by fun_prop
        exact ((kernelDD_cont u v hu).mul hramp.continuousOn).mul continuousOn_const

/-- Summing the single-hinge identity implements twice partial summation.
It holds at every real endpoint, including integer prime powers. -/
theorem psi_partial_summation (u v : ℝ) (hu : 1 < u) (huv : u ≤ v) :
    weightedMangoldt u v =
      (kernel v * psiLeft v - kernelD v * integratedPsi v) -
      (kernel u * psiLeft u - kernelD u * integratedPsi u) +
      ∫ t in u..v, kernelDD t * integratedPsi t := by
  unfold weightedMangoldt integerInterval
  rw [Finset.sum_filter]
  rw [psiLeft, integratedPsi_as_ramps v v le_rfl,
    psiLeft_as_steps u v huv, integratedPsi_as_ramps u v huv,
    ramp_integral_sum u v hu huv]
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro n hn
  have hnv := Nat.lt_ceil.mp (Finset.mem_range.mp hn)
  have h := congrArg (fun z : ℝ => z * ArithmeticFunction.vonMangoldt n)
    (single_ramp u v n hu huv hnv)
  by_cases hnu : (n:ℝ) < u
  · simp only [ite_eq_left hnu, ite_eq_right (not_le.mpr hnu)] at h ⊢
    linarith only [h]
  · have hun := le_of_not_gt hnu
    simp only [ite_eq_right hnu, ite_eq_left hun] at h ⊢
    unfold kernel at h ⊢
    simp only [div_eq_mul_inv,one_mul] at h ⊢
    linear_combination h

private theorem polynomial_partial_summation (c u v : ℝ) (hu : 1 < u) (huv : u ≤ v) :
    Real.log (Real.log v / Real.log u) =
      (kernel v*(v-Real.log (2*Real.pi)) - kernelD v*(v^2/2-v*Real.log (2*Real.pi)+c)) -
      (kernel u*(u-Real.log (2*Real.pi)) - kernelD u*(u^2/2-u*Real.log (2*Real.pi)+c)) +
      ∫ t in u..v, kernelDD t * (t^2/2-t*Real.log (2*Real.pi)+c) := by
  let primitive (t : ℝ) := Real.log (Real.log t) -
    (kernel t*(t-Real.log (2*Real.pi)) - kernelD t*(t^2/2-t*Real.log (2*Real.pi)+c))
  have hd (t : ℝ) (ht : t ∈ Set.Icc u v) :
      HasDerivAt primitive (kernelDD t * (t^2/2-t*Real.log (2*Real.pi)+c)) t := by
    have ht1 := hu.trans_le ht.1
    have ht0 : t ≠ 0 := by linarith
    have hl := (Real.log_pos ht1).ne'
    have hpoly : HasDerivAt (fun w : ℝ => w^2/2-w*Real.log (2*Real.pi)+c)
        (t-Real.log (2*Real.pi)) t := by
      convert (((((hasDerivAt_id t).pow 2).div_const 2).sub
        ((hasDerivAt_id t).mul_const (Real.log (2*Real.pi)))).add_const c) using 1 <;> simp
    have hlog := (Real.hasDerivAt_log hl).comp t (Real.hasDerivAt_log ht0)
    unfold primitive
    convert hlog.sub (((kernel_deriv t ht1).mul ((hasDerivAt_id t).sub_const
      (Real.log (2*Real.pi)))).sub
      ((kernelD_deriv t ht1).mul hpoly)) using 1
    · ext w
      simp
    · simp [kernel, div_eq_mul_inv]
      ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le huv
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => hd t ⟨ht.1.le,ht.2.le⟩)
    (by
      apply ContinuousOn.intervalIntegrable_of_Icc huv
      apply (kernelDD_cont u v hu).mul
      fun_prop)
  rw [Real.log_div (Real.log_pos (hu.trans_le huv)).ne' (Real.log_pos hu).ne']
  unfold primitive at hftc
  linarith only [hftc]

theorem twice_partial_summation (c u v : ℝ) (hu : 1 < u) (huv : u ≤ v) :
    weightedMangoldt u v - Real.log (Real.log v / Real.log u) =
      (kernel v * slopeError v - kernelD v * integratedError c v) -
      (kernel u * slopeError u - kernelD u * integratedError c u) +
      ∫ t in u..v, kernelDD t * integratedError c t := by
  rw [psi_partial_summation u v hu huv, polynomial_partial_summation c u v hu huv]
  have hint : (∫ t in u..v, kernelDD t * integratedError c t) =
      (∫ t in u..v, kernelDD t * integratedPsi t) -
      ∫ t in u..v, kernelDD t * (t^2/2-t*Real.log (2*Real.pi)+c) := by
    unfold integratedError
    simp only [mul_sub]
    apply intervalIntegral.integral_sub
    · exact ((kernelDD_cont u v hu).mul (integratedPsi_cont u v)).intervalIntegrable_of_Icc huv
    · apply ContinuousOn.intervalIntegrable_of_Icc huv
      apply (kernelDD_cont u v hu).mul
      fun_prop
  rw [hint]
  unfold integratedError slopeError
  ring

end
end ChenSections.UpperSupportProof
