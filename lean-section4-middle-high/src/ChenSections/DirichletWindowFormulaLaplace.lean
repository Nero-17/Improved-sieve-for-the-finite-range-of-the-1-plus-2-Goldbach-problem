import ChenSections.DirichletWindowFormulaPositive
import ChenSections.DirichletLaplaceKernel

namespace ChenSections.DirichletWindowFormula
open MeasureTheory Complex Filter Set Zeta23 Zeta23.ThmE DirichletLaplaceKernel
open scoped Topology ArithmeticFunction
noncomputable section

def spectralArch (κ q : ℕ) (k : ℝ → ℂ) : ℂ :=
  (1/(2*Real.pi):ℂ) * ∫ t : ℝ, paperFT k t * archWeight κ q t

theorem regularized_formula [GeneralizedRiemannHypothesis] {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hq : 1 < q) (hprim : χ.IsPrimitive) (hχ : χ ≠ 1) {a x : ℝ} (ha : 1/2 < a) (hx : 1 ≤ x) :
    let Z := LZeros (LSeam_of hq hprim)
    positiveSum χ a x = spectralArch (parity χ) q (oneSided a x)
      - ∑' ρ : Z.carrier, (Z.mult ρ : ℂ) * paperFT (oneSided a x) (gammaOf ρ)
      - ((x:ℂ)*(-logDeriv χ⁻¹.LFunction ((a+1/2:ℝ):ℂ)) -
        (-logDeriv χ⁻¹.LFunction ((a+1/2+1:ℝ):ℂ))) := by
  have ha0 : 0 < a := by linarith
  have hx0 : 0 < x := by linarith
  obtain ⟨C,hC⟩ := leftWeight_transform_decay ha0 hx0
  obtain ⟨_,h⟩ := oneSided_formula_of_decay χ hq hprim ha hx0 (leftWeight_integrable ha0 hx0) hC
  change _ = -(∑' n : ℕ, primeTerm (coeff χ) (oneSided a x) n) +
    spectralArch (parity χ) q (oneSided a x) at h
  rw [prime_split χ hχ ha hx] at h
  linear_combination h

def regularization (n : ℕ) : ℝ := 1/2 + 1/((n:ℝ)+1)

theorem regularization_gt (n : ℕ) : 1/2 < regularization n := by
  unfold regularization; linarith [show 0 < 1/((n:ℝ)+1) by positivity]

theorem regularization_tendsto : Tendsto regularization atTop (𝓝 (1/2)) := by
  unfold regularization
  simpa using
    tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat (a:=(1/2:ℝ))

theorem uniform_transform {a x : ℝ} (ha : 1/2 ≤ a) (ha' : a ≤ 3/2) (hx : 1 ≤ x) (t : ℝ) :
    ‖paperFT (oneSided a x) t‖ ≤ (2*x^3)/(1+t^2) := by
  have ha0 : 0 < a := by linarith
  apply (leftWeight_transform_bound ha0 (by linarith : 0 < x) t).trans
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hmin : 1/2 ≤ min (1:ℝ) a := le_min (by norm_num) ha
  have he : x^(a+1) ≤ x^(3:ℕ) := by
    rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hx (by norm_num; linarith)
  apply (div_le_iff₀ (lt_min (by norm_num) ha0)).2
  nlinarith [mul_le_mul_of_nonneg_left hmin (by positivity : 0 ≤ 2*x^3)]

theorem transform_tendsto_half {x : ℝ} (hx : 1 ≤ x) (t : ℝ) :
    Tendsto (fun n => paperFT (oneSided (regularization n) x) t) atTop
      (𝓝 (paperFT (oneSided (1/2) x) t)) := by
  have hx0 : 0 < x := by linarith
  change Tendsto (fun n => paperFT (leftWeight (regularization n) x) t) _ (𝓝 (paperFT (leftWeight _ x) t))
  have hft (n : ℕ) := leftWeight_transform (lt_trans (by norm_num : (0:ℝ) < 1/2) (regularization_gt n)) hx0 t
  simp_rw [hft]
  rw [leftWeight_transform (by norm_num) hx0]
  have hne : (0:ℂ) ≠ (x:ℂ) := by exact_mod_cast hx0.ne
  have hden : (((1/2:ℝ):ℂ)+ I*t) * (((1/2:ℝ):ℂ)+I*t+1) ≠ 0 := by
    apply mul_ne_zero <;> intro h <;> have hh := congrArg Complex.re h <;> norm_num at hh
  have hc : ContinuousAt (fun a : ℝ => (x:ℂ)^((a:ℂ)+I*t+1) / (((a:ℂ)+I*t)*((a:ℂ)+I*t+1))) (1/2) := by
    fun_prop (disch := first | exact hden | exact hne.symm)
  exact hc.tendsto.comp regularization_tendsto

end
end ChenSections.DirichletWindowFormula
