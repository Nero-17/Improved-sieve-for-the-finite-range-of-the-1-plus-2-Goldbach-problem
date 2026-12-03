import ChenSections.SectionFourQuadraticIntegral

namespace ChenSections.SectionFour.QuadraticMellin
open Real MeasureTheory Complex ChenMiddle.Conversion LowerSwitchedProofMellin
noncomputable section

theorem finite_inverse {ι : Type*} (S : Finset ι) (x : ι → ℝ) (a : ι → ℂ)
    {B : ℝ} (hB : 43≤B) (hx : ∀ i∈S,0<x i) :
    (∑ i∈S,a i*(quadraticProfile B 4 (x i):ℂ)) =
      (1/(2*Real.pi):ℝ) • ∫ t : ℝ, transform B (critical t) * ∑ i∈S,a i*(x i:ℂ)^(-critical t) := by
  have he (t : ℝ) : transform B (critical t)*(∑ i∈S,a i*(x i:ℂ)^(-critical t)) =
      ∑ i∈S,a i*((x i:ℂ)^(-critical t)*transform B (critical t)) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun i _ => by ring)
  simp_rw [he]
  rw [integral_finsetSum S (fun i hi => (inverse_integrable hB (hx i hi)).const_mul (a i)), Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [integral_const_mul,←inverse_profile hB (hx i hi),mul_smul_comm]

private theorem product_cpow {q r u N : ℝ} (hq : 0<q) (hr : 0<r) (hu : 0<u)
    (hN : 0<N) (s : ℂ) :
    ((q*r*u/N:ℝ):ℂ)^(-s)=(N:ℂ)^s*(q:ℂ)^(-s)*(r:ℂ)^(-s)*(u:ℂ)^(-s) := by
  have h (x : ℝ) (hx : 0<x) (z : ℂ) : (x:ℂ)^z=Complex.exp ((Real.log x:ℂ)*z) := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'),Complex.ofReal_log hx.le]
  rw [h _ (div_pos (mul_pos (mul_pos hq hr) hu) hN),h _ hN,h _ hq,h _ hr,h _ hu,
    Real.log_div (mul_pos (mul_pos hq hr) hu).ne' hN.ne',Real.log_mul (mul_pos hq hr).ne' hu.ne',
    Real.log_mul hq.ne' hr.ne']
  push_cast
  rw [←Complex.exp_add,←Complex.exp_add,←Complex.exp_add]
  congr 1; ring

theorem triple_columns (Q R U : Finset ℕ) (a b e : ℕ → ℂ)
    {B N : ℝ} (hB : 43≤B) (hN : 0<N)
    (hq : ∀ q∈Q,0<q) (hr : ∀ r∈R,0<r) (hu : ∀ u∈U,0<u) :
    (∑ q∈Q,∑ r∈R,∑ u∈U,a q*b r*e u*(quadraticProfile B 4 ((q:ℝ)*r*u/N):ℂ)) =
      (1/(2*Real.pi):ℝ) • ∫ t : ℝ, transform B (critical t)*((N:ℂ)^(critical t)*
        column Q a (critical t)*column R b (critical t)*column U e (critical t)) := by
  let S := Q ×ˢ (R ×ˢ U)
  let x (i : ℕ×ℕ×ℕ) := (i.1:ℝ)*i.2.1*i.2.2/N
  let coeff (i : ℕ×ℕ×ℕ) := a i.1*b i.2.1*e i.2.2
  have pos (i) (hi : i∈S) : 0<x i := by
    obtain ⟨hq',hru⟩ := Finset.mem_product.mp hi
    obtain ⟨hr',hu'⟩ := Finset.mem_product.mp hru
    exact div_pos (mul_pos (mul_pos (by exact_mod_cast hq _ hq') (by exact_mod_cast hr _ hr'))
      (by exact_mod_cast hu _ hu')) hN
  have he (t : ℝ) : (∑ i∈S,coeff i*(x i:ℂ)^(-critical t)) =
      (N:ℂ)^(critical t)*column Q a (critical t)*column R b (critical t)*column U e (critical t) := by
    rw [show (N:ℂ)^(critical t)*column Q a (critical t)*column R b (critical t)*column U e (critical t)=
      (N:ℂ)^(critical t)*(column Q a (critical t)*(column R b (critical t)*column U e (critical t))) by ring]
    simp only [S,Finset.sum_product,x,coeff,column]
    conv_rhs =>
      rw [Finset.sum_mul,Finset.mul_sum]
      enter [2,q]
      rw [Finset.sum_mul,Finset.mul_sum,Finset.mul_sum]
      enter [2,r]
      rw [Finset.mul_sum,Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q hq'
    apply Finset.sum_congr rfl
    intro r hr'
    apply Finset.sum_congr rfl
    intro u hu'
    rw [product_cpow (by exact_mod_cast hq _ hq') (by exact_mod_cast hr _ hr')
      (by exact_mod_cast hu _ hu') hN]
    simp only [Complex.ofReal_natCast]
    ring
  have h := finite_inverse S x coeff hB pos
  simpa only [he,S,x,coeff,Finset.sum_product] using h

end
end ChenSections.SectionFour.QuadraticMellin
