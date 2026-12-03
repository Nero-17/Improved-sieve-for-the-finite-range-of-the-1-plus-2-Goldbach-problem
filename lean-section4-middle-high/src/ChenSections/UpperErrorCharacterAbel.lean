import ChenSections.UpperErrorProjection
import ChenSections.UpperProduct
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

namespace ChenSections.UpperErrorCharacterAbel

open Real Finset MeasureTheory UpperProduct UpperErrorProjection
open scoped Interval

noncomputable section

def mangoldtCharacter {d : ℕ} (χ : DirichletCharacter ℂ d) (x : ℝ) : ℂ :=
  ∑ n ∈ Icc 0 ⌊x⌋₊, (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n:ZMod d)

def thetaCoefficient {d : ℕ} (χ : DirichletCharacter ℂ d) (n : ℕ) : ℂ :=
  if n.Prime then (log n:ℂ) * χ (n:ZMod d) else 0

def thetaCharacter {d : ℕ} (χ : DirichletCharacter ℂ d) (x : ℝ) : ℂ :=
  ∑ n ∈ Icc 0 ⌊x⌋₊, thetaCoefficient χ n

theorem theta_difference {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d)
    {x : ℝ} (hx : 1 ≤ x) :
    ‖mangoldtCharacter χ x - thetaCharacter χ x‖ ≤ 2*sqrt x*log x := by
  have h := (le_abs_self (Chebyshev.psi x - Chebyshev.theta x)).trans
    (Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log hx)
  apply le_trans _ h
  rw [mangoldtCharacter,thetaCharacter,Chebyshev.psi_eq_sum_Icc,Chebyshev.theta_eq_sum_Icc,
    sum_filter,← sum_sub_distrib,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans (sum_le_sum (fun n _ => ?_))
  by_cases hp : n.Prime
  · simp [thetaCoefficient,hp,ArithmeticFunction.vonMangoldt_apply_prime hp]
  · simp only [thetaCoefficient,hp,ite_false,sub_zero,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    rw [abs_of_nonneg (ArithmeticFunction.vonMangoldt_nonneg)]
    exact mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg (χ.norm_le_one _)

private theorem column_Icc {d : ℕ} (χ : DirichletCharacter ℂ d) (x : ℝ) :
    characterColumn (primesAtMost x) χ =
      ∑ n ∈ Icc 0 ⌊x⌋₊, if n.Prime then χ (n:ZMod d) else 0 := by
  simp only [characterColumn,primesAtMost,Nat.range_succ_eq_Icc_zero,sum_filter]

private theorem invlog_deriv {t : ℝ} (ht : 1<t) :
    HasDerivAt (fun y : ℝ => (log y)⁻¹) (-(t*log t^2)⁻¹) t := by
  have h := (hasDerivAt_log (by linarith : t ≠ 0)).inv (log_pos ht).ne'
  convert h using 1
  field_simp

theorem prime_character_abel {d : ℕ} (χ : DirichletCharacter ℂ d)
    {a x : ℝ} (ha : 1<a) (hax : a≤x) :
    characterColumn (primesAtMost x) χ - characterColumn (primesAtMost a) χ =
      ((log x)⁻¹:ℝ)*thetaCharacter χ x - ((log a)⁻¹:ℝ)*thetaCharacter χ a -
        ∫ t in Set.Ioc a x, (-(t*log t^2)⁻¹:ℝ)*thetaCharacter χ t := by
  let f (t : ℝ) : ℂ := ((log t)⁻¹:ℝ)
  have hd (t : ℝ) (ht : t ∈ Set.Icc a x) :
      HasDerivAt f ((-(t*log t^2)⁻¹:ℝ):ℂ) t := (invlog_deriv (ha.trans_le ht.1)).ofReal_comp
  have hi : IntegrableOn (deriv f) (Set.Icc a x) := by
    apply ContinuousOn.integrableOn_Icc
    apply ContinuousOn.congr (f := fun t : ℝ => ((-(t*log t^2)⁻¹:ℝ):ℂ))
    · intro t ht
      have ht0 : 0 < t := by linarith [ht.1]
      have hl : 0 < log t := log_pos (ha.trans_le ht.1)
      exact ContinuousAt.continuousWithinAt (by fun_prop (disch := positivity))
    · intro t ht
      exact (hd t ht).deriv
  have hab := sum_mul_eq_sub_sub_integral_mul (thetaCoefficient χ) (f:=f)
    (by linarith : 0≤a) hax (fun t ht => (hd t ht).differentiableAt) hi
  have hsub : Icc 0 ⌊a⌋₊ ⊆ Icc 0 ⌊x⌋₊ := Icc_subset_Icc le_rfl (Nat.floor_le_floor hax)
  have hdiff : Icc 0 ⌊x⌋₊ \ Icc 0 ⌊a⌋₊ = Ioc ⌊a⌋₊ ⌊x⌋₊ := by
    ext n
    simp only [mem_sdiff,mem_Icc,zero_le,true_and,mem_Ioc]
    omega
  rw [column_Icc,column_Icc,← sum_sdiff_eq_sub hsub,hdiff]
  calc
    _ = ∑ n ∈ Ioc ⌊a⌋₊ ⌊x⌋₊, f n * thetaCoefficient χ n := by
      apply sum_congr rfl
      intro n hn
      by_cases hp : n.Prime
      · have hl : log (n:ℝ) ≠ 0 := (log_pos (by exact_mod_cast hp.one_lt)).ne'
        simp only [f,thetaCoefficient,ite_eq_left hp,Complex.ofReal_inv,←mul_assoc,
          inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hl),one_mul]
      · simp [thetaCoefficient,hp]
    _ = _ := by
      rw [hab]
      congr 1
      apply setIntegral_congr_fun measurableSet_Ioc
      intro t ht
      exact congrArg (fun z => z*thetaCharacter χ t) (hd t ⟨ht.1.le,ht.2⟩).deriv

private theorem theta_norm {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d) (x : ℝ) :
    ‖thetaCharacter χ x‖ ≤ Chebyshev.theta x := by
  rw [thetaCharacter,Chebyshev.theta_eq_sum_Icc,sum_filter]
  apply (norm_sum_le _ _).trans (sum_le_sum (fun n _ => ?_))
  by_cases hp : n.Prime
  · have hn : 0 ≤ log (n:ℝ) := log_nonneg (by exact_mod_cast hp.one_le)
    simp only [thetaCoefficient,ite_eq_left hp,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hn]
    exact mul_le_of_le_one_right hn (χ.norm_le_one _)
  · simp [thetaCoefficient,hp]

private theorem column_norm {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d)
    {x : ℝ} (hx : 0 ≤ x) : ‖characterColumn (primesAtMost x) χ‖ ≤ x+1 := by
  calc
    _ ≤ ∑ n ∈ primesAtMost x, ‖χ (n:ZMod d)‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ primesAtMost x, (1:ℝ) := sum_le_sum fun n _ => χ.norm_le_one _
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,mul_one]
      have hc : (primesAtMost x).card ≤ ⌊x⌋₊ + 1 := (card_le_card (filter_subset _ _)).trans_eq (card_range _)
      exact (show ((primesAtMost x).card:ℝ) ≤ ⌊x⌋₊+1 by exact_mod_cast hc).trans
        (by linarith [Nat.floor_le hx])

private theorem theta_from_mangoldt {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d)
    {x A : ℝ} (hx : 1≤x) (h : ‖mangoldtCharacter χ x‖ ≤ A*sqrt x*log x^2) :
    ‖thetaCharacter χ x‖ ≤ A*sqrt x*log x^2 + 2*sqrt x*log x := by
  calc
    _ = ‖mangoldtCharacter χ x-(mangoldtCharacter χ x-thetaCharacter χ x)‖ := by abel_nf
    _ ≤ _ := (norm_sub_le _ _).trans (add_le_add h (theta_difference χ hx))

private theorem integral_bound {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d)
    {a x : ℝ} (ha : 1<a) (hal : 2≤log a) (hax : a≤x)
    (hpsi : ∀ t ∈ Set.Icc a x, ‖mangoldtCharacter χ t‖ ≤ 7*sqrt t*log t^2) :
    ‖∫ t in Set.Ioc a x, (-(t*log t^2)⁻¹:ℝ)*thetaCharacter χ t‖ ≤ 16*sqrt x := by
  have hint : IntervalIntegrable (fun t : ℝ => 8/sqrt t) volume a x := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hax]
    intro t ht
    have ht0 : 0<t := by linarith [ht.1]
    exact ContinuousAt.continuousWithinAt (by fun_prop (disch := positivity))
  have he : (∫ t in a..x, 8/sqrt t) = 16*sqrt x-16*sqrt a := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ hint
    rw [Set.uIcc_of_le hax]
    intro t ht
    have ht0 : 0<t := by linarith [ht.1]
    convert (hasDerivAt_sqrt ht0.ne').const_mul 16 using 1 <;> ring
  rw [←intervalIntegral.integral_of_le hax]
  apply (intervalIntegral.norm_integral_le_of_norm_le hax _ hint).trans (he.le.trans
    (by linarith [sqrt_nonneg a]))
  apply Filter.Eventually.of_forall
  intro t ht
  have ht0 : 0<t := by linarith [ht.1]
  have hl := hal.trans (log_le_log (by linarith) ht.1.le)
  have hθ := theta_from_mangoldt χ (by linarith [ht.1]) (hpsi t ⟨ht.1.le,ht.2⟩)
  have hθ' : ‖thetaCharacter χ t‖ ≤ 8*sqrt t*log t^2 := by
    have hm := mul_le_mul_of_nonneg_left (show 2*log t ≤ log t^2 by nlinarith) (sqrt_nonneg t)
    linarith only [hθ,hm]
  have hl0 : 0 < log t := by linarith
  have hp : 0 < (t*log t^2)⁻¹ := inv_pos.mpr (mul_pos ht0 (sq_pos_of_pos hl0))
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_neg,abs_of_pos hp]
  apply (mul_le_mul_of_nonneg_left hθ' (by positivity)).trans_eq
  field_simp [ht0.ne', hl0.ne', (sqrt_pos.mpr ht0).ne']
  nlinarith only [sq_sqrt ht0.le]

/-- Uniform conversion of true closed Mangoldt character sums to the closed
prime character sum, using a weaker bound below the top endpoint. -/
theorem primes_from_mangoldt_budget {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d)
    {x A B : ℝ} (hx : 0<x) (hl : 400≤log x) (hbudget : 22 ≤ (B-A)*log x)
    (hend : ‖mangoldtCharacter χ x‖ ≤ A*sqrt x*log x^2)
    (hwindow : ∀ t ∈ Set.Icc (sqrt x) x, ‖mangoldtCharacter χ t‖ ≤ 7*sqrt t*log t^2) :
    ‖characterColumn (primesAtMost x) χ‖ ≤ B*sqrt x*log x := by
  have hx1 : 1≤x := by linarith [log_le_sub_one_of_pos hx]
  have ha0 := sqrt_pos.mpr hx
  have hal : 2≤log (sqrt x) := by rw [log_sqrt hx.le]; linarith
  have ha : 1<sqrt x := by linarith [log_le_sub_one_of_pos ha0]
  have hax : sqrt x≤x := by nlinarith [sq_sqrt hx.le]
  have he := prime_character_abel χ ha hax
  have hI := integral_bound χ ha hal hax hwindow
  have hlp : 0<log x := by linarith
  have hp : ‖(((log x)⁻¹:ℝ):ℂ)*thetaCharacter χ x‖ ≤
      A*sqrt x*log x+2*sqrt x := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hlp)]
    apply (mul_le_mul_of_nonneg_left (theta_from_mangoldt χ hx1 hend) (by positivity)).trans_eq
    field_simp
  have haθ : ‖(((log (sqrt x))⁻¹:ℝ):ℂ)*thetaCharacter χ (sqrt x)‖ ≤ sqrt x := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (by linarith))]
    have h := (theta_norm χ (sqrt x)).trans (Chebyshev.theta_le_log4_mul_x ha0.le)
    rw [inv_mul_eq_div,div_le_iff₀ (by linarith)]
    exact h.trans (by
      have hlog4 : log 4≤2 := by
        rw [show (4:ℝ)=2*2 by norm_num,log_mul (by norm_num) (by norm_num)]
        linarith [log_two_lt_d9]
      nlinarith only [mul_le_mul_of_nonneg_right (hlog4.trans hal) ha0.le])
  have ht := (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add hp haθ)) hI)
  rw [← he] at ht
  have hs := (norm_add_le (characterColumn (primesAtMost x) χ-characterColumn (primesAtMost (sqrt x)) χ)
    (characterColumn (primesAtMost (sqrt x)) χ)).trans (add_le_add ht (column_norm χ ha0.le))
  rw [sub_add_cancel] at hs
  apply hs.trans
  nlinarith only [mul_le_mul_of_nonneg_right hbudget ha0.le,ha]

theorem primes_from_mangoldt {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d)
    {x : ℝ} (hx : 0<x) (hl : 400≤log x)
    (hend : ‖mangoldtCharacter χ x‖ ≤ 4.05*sqrt x*log x^2)
    (hwindow : ∀ t ∈ Set.Icc (sqrt x) x, ‖mangoldtCharacter χ t‖ ≤ 7*sqrt t*log t^2) :
    ‖characterColumn (primesAtMost x) χ‖ ≤ 4.2*sqrt x*log x :=
  primes_from_mangoldt_budget χ hx hl (by linarith) hend hwindow

end
end ChenSections.UpperErrorCharacterAbel
