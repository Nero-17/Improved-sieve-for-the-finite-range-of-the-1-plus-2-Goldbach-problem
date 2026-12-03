import ChenSections.UpperErrorCharacterAbel
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.Analysis.Analytic.Order

namespace ChenSections.UpperErrorCharacterDifference

open Real Finset UpperErrorCharacterAbel
noncomputable section

def integratedCharacter {q : ℕ} (χ : DirichletCharacter ℂ q) (x : ℝ) : ℂ :=
  ∑ n ∈ Icc 0 ⌊x⌋₊, ((x-(n:ℝ):ℝ):ℂ) * ((ArithmeticFunction.vonMangoldt n:ℂ)*χ (n:ZMod q))

def zeroDifference (ρ : ℂ) (x h : ℝ) : ℂ :=
  (((x+h:ℝ):ℂ)^(ρ+1)-(x:ℂ)^(ρ+1))/((h:ℂ)*ρ*(ρ+1))

/-- Quantitative transfer target for the primitive-character explicit formula.
The remainder is measured after differencing, so additive constants cancel. -/
def ExplicitFirstDifference {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (x h : ℝ) : Prop :=
  let term := fun ρ : {ρ : ℂ // χ.LFunction ρ=0 ∧ 0<ρ.re ∧ ρ.re<1} =>
    ((analyticOrderAt χ.LFunction ρ).toNat : ℂ)*zeroDifference ρ x h
  Summable (fun ρ => ‖term ρ‖) ∧
    ∃ R : ℂ, (integratedCharacter χ (x+h)-integratedCharacter χ x)/(h:ℂ) =
      -(∑' ρ, term ρ) + R ∧ ‖R‖ ≤ 0.01*sqrt x*log x^2

/-- A forward difference of the actual integrated Mangoldt character sum
recovers the closed-endpoint character sum up to the short interval cost. -/
theorem difference_to_mangoldt {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {x h : ℝ} (hx : 1≤x) (hh : 0<h) :
    ‖(integratedCharacter χ (x+h)-integratedCharacter χ x)/(h:ℂ)-mangoldtCharacter χ x‖ ≤
      (h+1)*log (x+h) := by
  have hx0 : 0 ≤ x := by linarith
  have hxh : x ≤ x+h := by linarith
  let f (n : ℕ) : ℂ := (ArithmeticFunction.vonMangoldt n:ℂ)*χ (n:ZMod q)
  let I := Icc 0 ⌊x⌋₊
  let J := Icc 0 ⌊x+h⌋₊
  have hsub : I ⊆ J := Icc_subset_Icc le_rfl (Nat.floor_le_floor hxh)
  have he (n : ℕ) : ((x+h-(n:ℝ):ℝ):ℂ)*f n = ((x-(n:ℝ):ℝ):ℂ)*f n+(h:ℂ)*f n := by
    push_cast; ring
  have heq : integratedCharacter χ (x+h)-integratedCharacter χ x-(h:ℂ)*mangoldtCharacter χ x =
      ∑ n ∈ J \ I, ((x+h-(n:ℝ):ℝ):ℂ)*f n := by
    change (∑ n ∈ J, ((x+h-(n:ℝ):ℝ):ℂ)*f n) - (∑ n ∈ I, ((x-(n:ℝ):ℝ):ℂ)*f n) -
      (h:ℂ)*(∑ n ∈ I, f n) = _
    rw [← sum_sdiff hsub]
    simp only [he,sum_add_distrib,mul_sum]
    abel
  have hflo : ⌊x⌋₊ ≤ ⌊x+h⌋₊ := Nat.floor_le_floor hxh
  have hdiff : J \ I = Ioc ⌊x⌋₊ ⌊x+h⌋₊ := by
    ext n
    simp only [I,J,mem_sdiff,mem_Icc,zero_le,true_and,mem_Ioc]
    omega
  have hcard : ((J \ I).card:ℝ) ≤ h+1 := by
    rw [hdiff,Nat.card_Ioc,Nat.cast_sub hflo]
    linarith [Nat.floor_le (hx0.trans hxh),Nat.lt_floor_add_one x]
  have hl : 0 ≤ log (x+h) := log_nonneg (hx.trans hxh)
  have hsum : ‖∑ n ∈ J \ I, ((x+h-(n:ℝ):ℝ):ℂ)*f n‖ ≤ (h+1)*log (x+h)*h := by
    calc
      _ ≤ ∑ n ∈ J \ I, ‖((x+h-(n:ℝ):ℝ):ℂ)*f n‖ := norm_sum_le _ _
      _ ≤ ∑ _n ∈ J \ I, (h*log (x+h)) := by
        apply sum_le_sum
        intro n hn
        rw [hdiff,mem_Ioc] at hn
        have hxlt : x<(n:ℝ) := (Nat.floor_lt hx0).mp hn.1
        have hnle : (n:ℝ)≤x+h := (Nat.le_floor_iff (hx0.trans hxh)).mp hn.2
        have hΛ := ArithmeticFunction.vonMangoldt_le_log.trans (log_le_log (by linarith) hnle)
        simp only [f,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hnle),
          abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
        apply mul_le_mul (by linarith) _ (by positivity) hh.le
        exact (mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg (χ.norm_le_one _)).trans hΛ
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul]
        nlinarith only [mul_le_mul_of_nonneg_right hcard (mul_nonneg hh.le hl)]
  have hid : (integratedCharacter χ (x+h)-integratedCharacter χ x)/(h:ℂ)-mangoldtCharacter χ x =
      (integratedCharacter χ (x+h)-integratedCharacter χ x-(h:ℂ)*mangoldtCharacter χ x)/(h:ℂ) := by
    field_simp [Complex.ofReal_ne_zero.mpr hh.ne']
  rw [hid,heq,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hh,div_le_iff₀ hh]
  exact hsum

end
end ChenSections.UpperErrorCharacterDifference
