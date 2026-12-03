import ChenSections.Section4SpectralArea
import ChenSections.Section4SpectralEnvelope

namespace ChenSections.Section4Spectrum
noncomputable section

/-- Positive Poisson kernel with its center translated to zero. -/
def poissonKernel (a x : ℝ) : ℝ := a/(a^2+x^2)

theorem kernel_decreasing {a x y : ℝ} (ha : 0<a) (hx : 0≤x) (hxy : x≤y) :
    poissonKernel a y ≤ poissonKernel a x :=
  div_le_div_of_nonneg_left ha.le (by positivity)
    (add_le_add le_rfl (pow_le_pow_left₀ hx hxy 2))

theorem tail_increasing {a x y : ℝ} (ha : 0<a) (hx : 0≤x) (hxy : x≤y) :
    x^2*poissonKernel a x ≤ y^2*poissonKernel a y := by
  unfold poissonKernel
  rw [←mul_div_assoc,←mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [mul_nonneg (mul_nonneg ha.le (sq_nonneg a))
    (sub_nonneg.mpr (pow_le_pow_left₀ hx hxy 2))]

def kernelValue (a c d x : ℚ) : ℚ := c/(1+x^2)+d*a/(a^2+x^2)

private theorem cast_kernel (a c d x : ℚ) :
    ((kernelValue a c d x:ℚ):ℝ) =
      (c:ℝ)*poissonKernel 1 x+(d:ℝ)*poissonKernel a x := by
  unfold kernelValue poissonKernel
  push_cast
  ring

/-- On each interval, compare the upper bound at its left end to the two kernels at its right.
On the unbounded last interval use monotonicity after multiplication by the squared frequency. -/
def covers (M F D a c d : ℚ) (x : ℚ) : List ℚ → Bool
  | [] => decide (0<x ∧ D≤x^2*kernelValue a c d x)
  | y::ys => decide (x<y ∧ (M≤kernelValue a c d y ∨
      (0<x ∧ F≤x*kernelValue a c d y) ∨ (0<x ∧ D≤x^2*kernelValue a c d y))) &&
      covers M F D a c d y ys

theorem covers_sound {M F D a c d x : ℚ} (ha : 0<a) (hc : 0≤c) (hd : 0≤d)
    (ys : List ℚ) (H : covers M F D a c d x ys=true) {t h : ℝ}
    (hx : 0≤x) (hxt : (x:ℝ)≤t) (hn : 0≤h) (hm : h≤M) (hf : h*t≤F) (hv : h*t^2≤D) :
    h ≤ (c:ℝ)*poissonKernel 1 t+(d:ℝ)*poissonKernel a t := by
  have ha' : 0<(a:ℝ) := by exact_mod_cast ha
  have hc' : 0≤(c:ℝ) := by exact_mod_cast hc
  have hd' : 0≤(d:ℝ) := by exact_mod_cast hd
  induction ys generalizing x with
  | nil =>
    have ht := of_decide_eq_true H
    change 0<x ∧ D≤x^2*kernelValue a c d x at ht
    have h₁ : (D:ℝ) ≤ (x:ℝ)^2*(kernelValue a c d x:ℚ) := by exact_mod_cast ht.2
    rw [cast_kernel,mul_add] at h₁
    have hx' : 0≤(x:ℝ) := by exact_mod_cast hx
    have ht' : 0<t := (show 0<(x:ℝ) by exact_mod_cast ht.1).trans_le hxt
    have hb := add_le_add (mul_le_mul_of_nonneg_left (tail_increasing (by norm_num : (0:ℝ)<1) hx' hxt) hc')
      (mul_le_mul_of_nonneg_left (tail_increasing ha' hx' hxt) hd')
    apply (mul_le_mul_iff_left₀ (sq_pos_of_pos ht')).mp
    nlinarith only [hv,h₁,hb]
  | cons y ys ih =>
    simp only [covers,Bool.and_eq_true,decide_eq_true_eq] at H
    have hy' : 0≤y := hx.trans H.1.1.le
    by_cases ht : t ≤ (y:ℝ)
    · have ht' : 0≤t := (by exact_mod_cast hx : 0≤(x:ℝ)).trans hxt
      have hy := add_le_add (mul_le_mul_of_nonneg_left (kernel_decreasing (by norm_num : (0:ℝ)<1) ht' ht) hc')
        (mul_le_mul_of_nonneg_left (kernel_decreasing ha' ht' ht) hd')
      rw [←cast_kernel] at hy
      apply le_trans ?_ hy
      rcases H.1.2 with hM | ⟨hx₁,hF⟩ | ⟨hx₁,hD⟩
      · exact hm.trans (by exact_mod_cast hM)
      · have hpos : 0<(x:ℝ) := by exact_mod_cast hx₁
        apply (mul_le_mul_iff_left₀ hpos).mp
        have hB : (F:ℝ) ≤ (x:ℝ)*(kernelValue a c d y:ℚ) := by exact_mod_cast hF
        nlinarith only [mul_le_mul_of_nonneg_left hxt hn,hf,hB]
      · have hpos : 0<(x:ℝ) := by exact_mod_cast hx₁
        apply (mul_le_mul_iff_left₀ (sq_pos_of_pos hpos)).mp
        have hB : (D:ℝ) ≤ (x:ℝ)^2*(kernelValue a c d y:ℚ) := by exact_mod_cast hD
        nlinarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hpos.le hxt 2) hn,hv,hB]
    · exact ih H.2 hy' (le_of_not_ge ht)

end
end ChenSections.Section4Spectrum
