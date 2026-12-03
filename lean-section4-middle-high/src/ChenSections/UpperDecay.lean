import Mathlib.Analysis.Complex.ExponentialBounds
import ChenSections.UpperPositivity
import Mathlib.Tactic

/-! Half-line bounds for the switched remainder and discarded complements. -/
namespace ChenSections.UpperDecay

open Real

/-- Beyond x₀ ≥ k/c, the function x^k exp(−cx) decreases. -/
theorem power_exp_bound (k : ℕ) {c x₀ x : ℝ}
    (h₀ : 0 < x₀) (hx : x₀ ≤ x) (hdecay : (k : ℝ) ≤ c*x₀) :
    x^k * exp (-c*x) ≤ x₀^k * exp (-c*x₀) := by
  have hlin : x/x₀ ≤ exp (x/x₀-1) := by linarith [add_one_le_exp (x/x₀-1)]
  have he : (k:ℝ)*(x/x₀-1) ≤ c*(x-x₀) := by
    rw [show (k:ℝ)*(x/x₀-1) = ((k:ℝ)/x₀)*(x-x₀) by field_simp]
    exact mul_le_mul_of_nonneg_right ((div_le_iff₀ h₀).2 hdecay) (by linarith)
  have hp : (x/x₀)^k ≤ exp (c*(x-x₀)) := by
    calc
      _ ≤ exp (x/x₀-1)^k := pow_le_pow_left₀ (div_nonneg (h₀.le.trans hx) h₀.le) hlin _
      _ = exp ((k:ℝ)*(x/x₀-1)) := (exp_nat_mul _ _).symm
      _ ≤ _ := exp_le_exp.mpr he
  rw [div_pow, div_le_iff₀ (pow_pos h₀ _)] at hp
  calc
    _ ≤ (exp (c*(x-x₀))*x₀^k) * exp (-c*x) := mul_le_mul_of_nonneg_right hp (exp_pos _).le
    _ = x₀^k * (exp (c*(x-x₀)) * exp (-c*x)) := by ring
    _ = _ := by rw [←exp_add]; congr 2; ring

private theorem exp_bound_at_cutoff :
    exp (-(0.089/6)*4600) ≤ (2:ℝ)^(-98:ℤ) := by
  calc
    _ ≤ exp (-((98:ℕ)*log 2)) := by apply exp_le_exp.mpr; norm_num; linarith [log_two_lt_d9]
    _ = _ := by rw [exp_neg, exp_nat_mul, exp_log (by norm_num)]; norm_num

private theorem block_log_lower : (0.0001/1.0001 : ℝ) ≤ log 1.0001 := by
  have h := log_le_sub_one_of_pos (by norm_num : 0 < (1.0001:ℝ)⁻¹)
  rw [log_inv] at h
  norm_num at h ⊢
  linarith

/-- Actual expression in equation (tail-rect), uniformly on the half-line. -/
theorem switched_remainder (L : ℝ) (hL : 4600 ≤ L) :
    36*√(1.0001:ℝ) / (0.74*log 1.0001*L^3) +
      13*1.0001*L^5 / (0.74*log 1.0001)*exp (-0.089*L/6) < 0.000007 := by
  have hlog₀ : (0:ℝ) < log 1.0001 := log_pos (by norm_num)
  have hs : √(1.0001:ℝ) ≤ 1.0001 := by nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 1.0001)]
  have hL₀ : 0 ≤ L := by linarith
  have h₁ : 36*√(1.0001:ℝ)/(0.74*log 1.0001*L^3) ≤
      36*1.0001/(0.74*(0.0001/1.0001)*4600^3) := by
    gcongr
    exact block_log_lower
  have hdec := power_exp_bound 5 (c := 0.089/6) (by norm_num : (0:ℝ)<4600) hL (by norm_num)
  have h₂ : L^5 * exp (-0.089*L/6) ≤ 4600^5*(2:ℝ)^(-98:ℤ) := by
    rw [show -0.089*L/6 = -(0.089/6)*L by ring]
    exact hdec.trans (mul_le_mul_of_nonneg_left exp_bound_at_cutoff (by norm_num))
  have h₃ : 13*1.0001/(0.74*log 1.0001) ≤ 13*1.0001/(0.74*(0.0001/1.0001)) := by
    gcongr
    exact block_log_lower
  calc
    _ = 36*√(1.0001:ℝ)/(0.74*log 1.0001*L^3) +
        (13*1.0001/(0.74*log 1.0001))*(L^5*exp (-0.089*L/6)) := by ring
    _ ≤ 36*1.0001/(0.74*(0.0001/1.0001)*4600^3) +
       (13*1.0001/(0.74*(0.0001/1.0001)))*(4600^5*(2:ℝ)^(-98:ℤ)) :=
      add_le_add h₁ (mul_le_mul h₃ h₂ (by positivity) (by norm_num))
    _ < _ := by norm_num

/-- Bound for the three exceptional contributions after normalization. -/
theorem residual (L : ℝ) (hL : 4600 ≤ L) :
    L^2*(2*exp (-0.089*L) + exp (-(1-1/3)*L) + exp (-L))/0.74 < 0.0000003 := by
  have hL₀ : 0 ≤ L := by linarith
  have hdec := power_exp_bound 2 (c := 0.089/6) (by norm_num : (0:ℝ)<4600) hL (by norm_num)
  have h₂ : L^2*exp (-(0.089/6)*L) ≤ 4600^2*(2:ℝ)^(-98:ℤ) :=
    hdec.trans (mul_le_mul_of_nonneg_left exp_bound_at_cutoff (by norm_num))
  have ha : exp (-0.089*L) ≤ exp (-(0.089/6)*L) := exp_le_exp.mpr (by linarith)
  have hb : exp (-(1-1/3)*L) ≤ exp (-(0.089/6)*L) := exp_le_exp.mpr (by linarith)
  have hc : exp (-L) ≤ exp (-(0.089/6)*L) := exp_le_exp.mpr (by linarith)
  apply (div_lt_iff₀ (by norm_num)).2
  calc
    _ ≤ L^2*(4*exp (-(0.089/6)*L)) := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
    _ = 4*(L^2*exp (-(0.089/6)*L)) := by ring
    _ ≤ 4*(4600^2*(2:ℝ)^(-98:ℤ)) := mul_le_mul_of_nonneg_left h₂ (by norm_num)
    _ < _ := by norm_num


/-- Reduced forms of (tail-m0), (tail-m1) and (tail-m2) after substitution
of the two linear-sieve integral identities. -/
noncomputable def lowerMain (eGamma I₀ : ℝ) : ℝ :=
  (1-10^(-10:ℤ))*2*eGamma/0.4786 *
    (log (0.4786/0.089-1) + I₀)

noncomputable def ordinaryMain (L eGamma I₁ : ℝ) : ℝ :=
  (1+2/L)*(1+10^(-10:ℤ))/(2*0.089*(1-10^(-15:ℤ))) *
    (2*eGamma/(0.4786/0.089) *
      (log ((0.4786/0.089-1)*(1/3)/(0.4786-1/3)) + I₁) +
      4*eGamma*0.089/(0.4786-1/3)/L^2)

noncomputable def switchedMain (L eGamma c : ℝ) : ℝ :=
  (1+10^(-10:ℤ))*eGamma/0.474*1.0001*(1+4/L) *
    (c+2/L^2 + (log ((1/3)/0.089)+2/L^2)*(6*log 1.0001/L + 8/L^2))

/-- The complete uniform main-term budget from enclosures for the four
scalar inputs. The two logarithms of the sieve parameters are certified
directly in UpperPositivity. -/
theorem uniform_main_budget {L eGamma I₀ I₁ c : ℝ} (hL : 4600 ≤ L)
    (heLo : 1.78107 ≤ eGamma) (heHi : eGamma ≤ 1.78108)
    (h₀ : 0.0320 ≤ I₀) (h₁ : I₁ ≤ 0.1292) (hc : c ≤ 0.56071) :
    11.2273 < lowerMain eGamma I₀ ∧ ordinaryMain L eGamma I₁ < 9.0704 ∧
    switchedMain L eGamma c < 2.1090 := by
  have hLpos : 0 < L := by linarith
  have hePos : 0 < eGamma := by linarith
  obtain ⟨hlog₀,hlog₁,hlog₂⟩ := UpperPositivity.scalar_logarithms
  obtain ⟨hnum₀,hnum₁,hnum₂,_⟩ := UpperPositivity.endpoint_budgets
  have h₂L : 2/L^2 ≤ 2/(4600:ℝ)^2 := by gcongr
  have h₄L : 4/L ≤ 4/(4600:ℝ) := by gcongr
  have h₆L : 6*log 1.0001/L ≤ 6*0.0001/4600 := by
    have hl := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 1.0001)
    gcongr; linarith
  have h₈L : 8/L^2 ≤ 8/(4600:ℝ)^2 := by gcongr
  constructor
  · apply hnum₀.trans_le
    unfold lowerMain
    gcongr
  constructor
  · unfold ordinaryMain
    apply lt_of_le_of_lt _ hnum₁
    have hs :
        2*eGamma/(0.4786/0.089)*(log ((0.4786/0.089-1)*(1/3)/(0.4786-1/3))+I₁)
          ≤ 2*1.78108/(0.4786/0.089)*(2.30706+0.1292) := by
      calc
        _ ≤ 2*eGamma/(0.4786/0.089)*(2.30706+0.1292) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ ≤ _ := by gcongr
    have ht : 4*eGamma*0.089/(0.4786-1/3)/L^2 ≤
        4*1.78108*0.089/(0.4786-1/3)/4600^2 := by gcongr
    calc
      _ ≤ (1+2/L)*(1+10^(-10:ℤ))/(2*0.089*(1-10^(-15:ℤ))) *
            (2*1.78108/(0.4786/0.089)*(2.30706+0.1292) +
              4*1.78108*0.089/(0.4786-1/3)/4600^2) := by
        apply mul_le_mul_of_nonneg_left (add_le_add hs ht)
        apply div_nonneg (by positivity) (by norm_num)
      _ ≤ _ := by gcongr
  · unfold switchedMain
    apply lt_of_le_of_lt _ hnum₂
    have hu : (log ((1/3)/0.089)+2/L^2)*(6*log 1.0001/L+8/L^2) ≤
        (1.32051+2/4600^2)*(6*0.0001/4600+8/4600^2) := by
      apply mul_le_mul (add_le_add hlog₂.le h₂L) (add_le_add h₆L h₈L)
      · have : 0 ≤ log 1.0001 := log_nonneg (by norm_num)
        positivity
      · norm_num
    calc
      _ ≤ (1+10^(-10:ℤ))*eGamma/0.474*1.0001*(1+4/L) *
          (0.56071+2/4600^2+(1.32051+2/4600^2)*(6*0.0001/4600+8/4600^2)) := by
        apply mul_le_mul_of_nonneg_left (add_le_add (add_le_add hc h₂L) hu)
        positivity
      _ ≤ _ := by gcongr

end ChenSections.UpperDecay

