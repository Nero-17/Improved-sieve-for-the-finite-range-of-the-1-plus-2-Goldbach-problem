import ChenSections.LowerSwitch
import Mathlib.Analysis.MellinInversion
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Exact Mellin transform and inversion of the compact weight on the two
large-prime windows. All transforms use Lebesgue measure. -/

namespace ChenSections.LowerSwitchedProofMellin

open MeasureTheory Complex Set
open scoped BigOperators
noncomputable section

def weight (x : ℝ) : ℂ :=
  ((max x 0 * max (1-x) 0 * (1-LowerSwitch.logTruncation x / 43) : ℝ) : ℂ)

theorem weight_on_interval {x : ℝ} (hx : 0 ≤ x) (h1 : x ≤ 1) :
    weight x = (LowerSwitch.switchedWeight x : ℂ) := by
  simp [weight, LowerSwitch.switchedWeight, max_eq_left hx, max_eq_left (sub_nonneg.mpr h1)]

theorem weight_outside {x : ℝ} (h : 1 ≤ x) : weight x = 0 := by
  simp [weight, max_eq_right (sub_nonpos.mpr h)]

private theorem continuous_weight : Continuous weight := by
  unfold weight LowerSwitch.logTruncation
  fun_prop

private def mono (n : ℕ) (x : ℝ) : ℂ :=
  (Ioc (0:ℝ) 1).indicator (fun t => (t:ℂ)^n) x

private def block (n : ℕ) (x : ℝ) : ℂ := mono (n+1) x - mono (n+2) x

def kernel (n : ℕ) (s : ℂ) : ℂ := 1 / ((s+(n:ℂ)+1)*(s+(n:ℂ)+2))

private def coefficients : List (ℕ × ℂ) :=
  [(0,1),(1,-1/43),(2,-1/86),(3,-1/129),(4,-1/172)]

def transform (s : ℂ) : ℂ := (coefficients.map (fun (n,c) => c * kernel n s)).sum

private theorem mono_mellin (n : ℕ) {s : ℂ} (hs : 0 < s.re) :
    HasMellin (mono n) s (1/(s+(n:ℂ))) := by
  have h := hasMellin_cpow_Ioc (n:ℂ) (s:=s) (by simp; positivity)
  change HasMellin ((Ioc (0:ℝ) 1).indicator (fun t => (t:ℂ)^n)) s _
  simpa [Complex.cpow_natCast] using h

private theorem kernel_den_ne (n : ℕ) {s : ℂ} (hs : 0 < s.re) :
    s + (n:ℂ) + 1 ≠ 0 ∧ s + (n:ℂ) + 2 ≠ 0 := by
  constructor <;> intro he <;> have hh := congrArg Complex.re he <;> simp at hh <;>
    linarith [Nat.cast_nonneg (α:=ℝ) n]

private theorem block_mellin (n : ℕ) {s : ℂ} (hs : 0 < s.re) :
    HasMellin (block n) s (kernel n s) := by
  have h₁ := mono_mellin (n+1) hs
  have h₂ := mono_mellin (n+2) hs
  have h := hasMellin_sub h₁.1 h₂.1
  rw [h₁.2,h₂.2] at h
  refine ⟨h.1, h.2.trans ?_⟩
  have hn := kernel_den_ne n hs
  unfold kernel
  push_cast
  rw [← add_assoc, ← add_assoc]
  field_simp [hn.1,hn.2]
  ring

private theorem basis_mellin (xs : List (ℕ × ℂ)) {s : ℂ} (hs : 0 < s.re) :
    HasMellin (fun x => (xs.map (fun (n,c) => c * block n x)).sum) s
      (xs.map (fun (n,c) => c * kernel n s)).sum := by
  induction xs with
  | nil => simp [HasMellin, MellinConvergent, mellin]
  | cons a xs ih =>
    obtain ⟨n,c⟩ := a
    have hb := block_mellin n hs
    have hc := hasMellin_const_smul hb.1 c
    rw [hb.2] at hc
    have h := hasMellin_add hc.1 ih.1
    rw [hc.2,ih.2] at h
    simpa [smul_eq_mul] using h

private theorem weight_eq : weight =
    fun x => (coefficients.map (fun (n,c) => c * block n x)).sum := by
  funext x
  by_cases hx : 0 < x
  · by_cases h1 : x ≤ 1
    · have hi : x ∈ Ioc (0:ℝ) 1 := ⟨hx,h1⟩
      simp [weight,coefficients,block,mono,hi,max_eq_left hx.le,
        max_eq_left (sub_nonneg.mpr h1),LowerSwitch.logTruncation]
      ring
    · have hi : x ∉ Ioc (0:ℝ) 1 := fun h => h1 h.2
      simp [weight_outside (le_of_lt (lt_of_not_ge h1)),coefficients,block,mono,hi]
  · have hi : x ∉ Ioc (0:ℝ) 1 := fun h => hx h.1
    simp [weight,coefficients,block,mono,hi,max_eq_right (le_of_not_gt hx)]

theorem weight_hasMellin {s : ℂ} (hs : 0 < s.re) : HasMellin weight s (transform s) := by
  rw [weight_eq]
  exact basis_mellin coefficients hs

def critical (v : ℝ) : ℂ := (1/2 : ℂ) + (v:ℂ)*I

@[simp] theorem critical_re (v : ℝ) : (critical v).re = 1/2 := by norm_num [critical]

private theorem kernel_majorant (n : ℕ) (v : ℝ) :
    ‖kernel n (critical v)‖ ≤ (1+v^2)⁻¹ := by
  have hA : 1+v^2 ≤ ‖critical v+(n:ℂ)+1‖^2 := by
    rw [Complex.sq_norm]
    norm_num [Complex.normSq_apply, critical]
    nlinarith [Nat.cast_nonneg (α:=ℝ) n, sq_nonneg (n:ℝ)]
  have hB : 1+v^2 ≤ ‖critical v+(n:ℂ)+2‖^2 := by
    rw [Complex.sq_norm]
    norm_num [Complex.normSq_apply, critical]
    nlinarith [Nat.cast_nonneg (α:=ℝ) n, sq_nonneg (n:ℝ)]
  have hs : 0 ≤ 1+v^2 := by positivity
  have hA' := Real.sqrt_le_sqrt hA
  have hB' := Real.sqrt_le_sqrt hB
  rw [Real.sqrt_sq (norm_nonneg _)] at hA' hB'
  have hAB := mul_le_mul hA' hB' (Real.sqrt_nonneg _) (norm_nonneg _)
  rw [← sq,Real.sq_sqrt hs] at hAB
  rw [kernel,one_div,norm_inv,norm_mul]
  exact inv_anti₀ (by positivity) hAB

private theorem kernel_integrable (n : ℕ) : Integrable (fun v => kernel n (critical v)) := by
  have hc : Continuous (fun v => kernel n (critical v)) := by
    unfold kernel
    apply Continuous.div continuous_const
    · unfold critical
      fun_prop
    · intro v
      have hn := kernel_den_ne n (s:=critical v) (by simp)
      exact mul_ne_zero hn.1 hn.2
  exact integrable_inv_one_add_sq.mono' hc.aestronglyMeasurable
    (Filter.Eventually.of_forall (kernel_majorant n))

private theorem basis_integrable (xs : List (ℕ × ℂ)) :
    Integrable (fun v => (xs.map (fun (n,c) => c * kernel n (critical v))).sum) := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨n,c⟩ := a
    apply (((kernel_integrable n).const_mul c).add ih).congr
    filter_upwards with v
    rfl

theorem inverse_weight {x : ℝ} (hx : 0 < x) :
    (1 / (2*Real.pi) : ℝ) •
      (∫ v : ℝ, (x:ℂ)^(-critical v) * transform (critical v)) = weight x := by
  have hs : MellinConvergent weight (1/2 : ℝ) :=
    (weight_hasMellin (by norm_num)).1
  have hline (v:ℝ) : mellin weight (critical v) = transform (critical v) :=
    (weight_hasMellin (by simp)).2
  have hcrit (v : ℝ) : (((1/2:ℝ):ℂ) + (v:ℂ)*I) = critical v := by norm_num [critical]
  have hv : VerticalIntegrable (mellin weight) (1/2:ℝ) := by
    change Integrable (fun v : ℝ => mellin weight (((1/2:ℝ):ℂ) + (v:ℂ)*I))
    simp_rw [hcrit,hline]
    exact basis_integrable coefficients
  have h := mellinInv_mellin_eq (1/2:ℝ) weight hx hs hv (continuous_weight.continuousAt)
  simpa only [mellinInv,hcrit,smul_eq_mul,hline] using h

private theorem transform_continuous :
    Continuous (fun v => transform (critical v)) := by
  suffices hc : ∀ n, Continuous (fun v => kernel n (critical v)) by
    unfold transform
    simp [coefficients]
    fun_prop
  intro n
  unfold kernel
  apply Continuous.div continuous_const
  · unfold critical; fun_prop
  · intro v
    obtain ⟨h₁,h₂⟩ := kernel_den_ne n (s:=critical v) (by simp)
    exact mul_ne_zero h₁ h₂

private theorem inverse_integrable {x : ℝ} (hx : 0 < x) :
    Integrable (fun v => (x:ℂ)^(-critical v) * transform (critical v)) := by
  have hc : Continuous (fun v => (x:ℂ)^(-critical v) * transform (critical v)) := by
    apply Continuous.mul _ transform_continuous
    have hx' : (x:ℂ) ≠ 0 := by exact_mod_cast hx.ne'
    simp_rw [Complex.cpow_def_of_ne_zero hx']
    unfold critical
    fun_prop
  have hT : Integrable (fun v => transform (critical v)) := basis_integrable coefficients
  apply ((hT.norm).const_mul (x ^ (-(1/2):ℝ))).mono' hc.aestronglyMeasurable
  filter_upwards with v
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx]
  simp [critical]

/-- Mellin inversion commutes with any actual finite array of arithmetic
coefficients (including complex character values and both real windows). -/
theorem finite_inverse {ι : Type*} (S : Finset ι) (x : ι → ℝ) (a : ι → ℂ)
    (hx : ∀ i ∈ S, 0 < x i) :
    (∑ i ∈ S, a i * weight (x i)) =
      (1/(2*Real.pi):ℝ) •
        ∫ v : ℝ, transform (critical v) * ∑ i ∈ S, a i * (x i:ℂ)^(-critical v) := by
  have he (v : ℝ) : transform (critical v) * (∑ i ∈ S, a i * (x i:ℂ)^(-critical v)) =
      ∑ i ∈ S, a i * ((x i:ℂ)^(-critical v) * transform (critical v)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  simp_rw [he]
  rw [integral_finsetSum S (fun i hi => (inverse_integrable (hx i hi)).const_mul (a i))]
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [integral_const_mul, ← inverse_weight (hx i hi), mul_smul_comm]

private theorem cpow_log {x : ℝ} (hx : 0 < x) (z : ℂ) :
    (x:ℂ)^z = Complex.exp ((Real.log x : ℂ)*z) := by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hx.ne'),Complex.ofReal_log hx.le]

private theorem product_cpow {q r u N : ℝ} (hq : 0 < q) (hr : 0 < r) (hu : 0 < u)
    (hN : 0 < N) (s : ℂ) :
    ((q*r*u/N:ℝ):ℂ)^(-s) = (N:ℂ)^s * (q:ℂ)^(-s) * (r:ℂ)^(-s) * (u:ℂ)^(-s) := by
  rw [cpow_log (div_pos (mul_pos (mul_pos hq hr) hu) hN), cpow_log hN,cpow_log hq,
    cpow_log hr,cpow_log hu,Real.log_div (mul_pos (mul_pos hq hr) hu).ne' hN.ne',
    Real.log_mul (mul_pos hq hr).ne' hu.ne',Real.log_mul hq.ne' hr.ne']
  push_cast
  rw [← Complex.exp_add,← Complex.exp_add,← Complex.exp_add]
  congr 1
  ring

def column (numbers : Finset ℕ) (a : ℕ → ℂ) (s : ℂ) : ℂ :=
  ∑ n ∈ numbers, a n * (n:ℂ)^(-s)

theorem continuous_transform_on_line : Continuous (fun v => transform (critical v)) :=
  transform_continuous

theorem continuous_column_on_line (s : Finset ℕ) (a : ℕ → ℂ) (hs : ∀ n ∈ s, 0 < n) :
    Continuous (fun v => column s a (critical v)) := by
  unfold column
  apply continuous_finsetSum
  intro n hn
  have hne : (n:ℂ) ≠ 0 := by exact_mod_cast (hs n hn).ne'
  simp_rw [Complex.cpow_def_of_ne_zero hne]
  unfold critical
  fun_prop

private theorem reverse_sums (Q P : Finset ℕ) (F : ℕ → ℕ → ℕ → ℂ) :
    (∑ q ∈ Q, ∑ r ∈ P, ∑ u ∈ P, F q r u) =
      ∑ u ∈ P, ∑ r ∈ P, ∑ q ∈ Q, F q r u := by
  conv_lhs =>
    enter [2,q]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u hu
  rw [Finset.sum_comm]

/-- The exact Q·P² factorization on each of the two short-prime pieces. The
two long sums use the same finite set and the same coefficients, including
the diagonal. The compact weight removes triples with product above N. -/
theorem triple_factorization (Q P : Finset ℕ) (a b : ℕ → ℂ) {N : ℝ} (hN : 0 < N)
    (hQ : ∀ q ∈ Q, 0 < q) (hP : ∀ p ∈ P, 0 < p) :
    (∑ q ∈ Q, ∑ r ∈ P, ∑ u ∈ P,
      a q * b r * b u * weight ((q:ℝ)*r*u/N)) =
      (1/(2*Real.pi):ℝ) • ∫ v : ℝ, transform (critical v) *
        ((N:ℂ)^(critical v) * column Q a (critical v) * (column P b (critical v))^2) := by
  let S := Q ×ˢ (P ×ˢ P)
  let args (t : ℕ × ℕ × ℕ) := (t.1:ℝ)*t.2.1*t.2.2/N
  let coeff (t : ℕ × ℕ × ℕ) := a t.1 * b t.2.1 * b t.2.2
  have pos (t) (ht : t ∈ S) : 0 < args t := by
    obtain ⟨hq,hru⟩ := Finset.mem_product.mp ht
    obtain ⟨hr,hu⟩ := Finset.mem_product.mp hru
    exact div_pos (mul_pos (mul_pos (by exact_mod_cast hQ _ hq) (by exact_mod_cast hP _ hr))
      (by exact_mod_cast hP _ hu)) hN
  have he (v : ℝ) : (∑ i ∈ S, coeff i * (args i:ℂ)^(-critical v)) =
      (N:ℂ)^(critical v) * column Q a (critical v) * (column P b (critical v))^2 := by
    simp only [S,Finset.sum_product,args,coeff,column,sq,Finset.mul_sum,Finset.sum_mul]
    rw [← reverse_sums Q P (fun q r u => (N:ℂ)^(critical v) *
      (a q * (q:ℂ)^(-critical v)) *
      (b r*(r:ℂ)^(-critical v) * (b u*(u:ℂ)^(-critical v))))]
    apply Finset.sum_congr rfl
    intro q hq
    apply Finset.sum_congr rfl
    intro r hr
    apply Finset.sum_congr rfl
    intro u hu
    rw [product_cpow (by exact_mod_cast hQ _ hq) (by exact_mod_cast hP _ hr)
      (by exact_mod_cast hP _ hu) hN]
    simp only [Complex.ofReal_natCast]
    ring
  have h := finite_inverse S args coeff pos
  simp_rw [he] at h
  simpa only [S,args,coeff,Finset.sum_product] using h

end
end ChenSections.LowerSwitchedProofMellin
