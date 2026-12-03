import ChenSections.UpperErrorCharacterDifference
import ChenSections.DirichletWindowFormulaZeros

namespace ChenSections.DirichletWindowFormula
open MeasureTheory Complex Filter Set Zeta23 Zeta23.ThmE
open UpperErrorCharacterDifference UpperErrorCharacterAbel
open scoped Topology ArithmeticFunction
noncomputable section

theorem jensen_multiplicity {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hq : 1 < q) (hprim : χ.IsPrimitive) (ρ : (LZeros (LSeam_of hq hprim)).carrier) :
    (LZeros (LSeam_of hq hprim)).mult ρ = (analyticOrderAt χ.LFunction (ρ:ℂ)).toNat := rfl

/-- An arbitrary finite subset of the genuine zero carrier embeds into the complex plane,
preserving each analytic multiplicity exactly once. -/
theorem zero_norm_tsum_of_finite [GeneralizedRiemannHypothesis] {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hq : 1 < q) (hprim : χ.IsPrimitive) {x h B : ℝ}
    (hfinite : ∀ F : Finset ℂ, (∀ ρ ∈ F, ρ.re = 1/2) →
      ∑ ρ ∈ F, ((analyticOrderAt χ.LFunction ρ).toNat:ℝ) * ‖zeroDifference ρ x h‖ ≤ B) :
    let Z := LZeros (LSeam_of hq hprim)
    ∑' ρ : Z.carrier, ‖(Z.mult ρ:ℂ) * zeroDifference ρ x h‖ ≤ B := by
  classical
  let Z := LZeros (LSeam_of hq hprim)
  apply Real.tsum_le_of_sum_le (fun _ => norm_nonneg _)
  intro F
  let embed : Z.carrier ↪ ℂ := Function.Embedding.subtype _
  have hline (ρ : ℂ) (hρ : ρ ∈ F.map embed) : ρ.re = 1/2 := by
    obtain ⟨z,_,rfl⟩ := Finset.mem_map.mp hρ
    have he : (z:ℂ)-1/2 = ((z:ℂ).im:ℂ)*Complex.I :=
      (div_eq_iff Complex.I_ne_zero).mp (actual_gamma hprim z.prop)
    have hre := congrArg Complex.re he
    change (z:ℂ).re = 1/2
    simpa using sub_eq_zero.mp (show (z:ℂ).re-1/2 = 0 by simpa using hre)
  have hf := hfinite (F.map embed) hline
  rw [Finset.sum_map] at hf
  have hval (z : Z.carrier) : embed z = (z:ℂ) := rfl
  simpa only [hval,norm_mul,Complex.norm_natCast,LZeros_mult,zeroMultL] using hf

theorem desmoothing_cost {x : ℝ} (hx : 0 < x) (hL : 200 ≤ Real.log x) :
    (Real.sqrt x+1)*Real.log (x+Real.sqrt x) ≤ 0.02*Real.sqrt x*(Real.log x)^2 := by
  have hx2 : 2 ≤ x := by linarith [Real.log_le_sub_one_of_pos hx]
  have hs : 1 ≤ Real.sqrt x := by
    rw [Real.le_sqrt (by norm_num) hx.le]; linarith
  have hsx : Real.sqrt x ≤ x := by
    nlinarith [Real.sq_sqrt hx.le,mul_nonneg (sub_nonneg.mpr hs) (Real.sqrt_nonneg x)]
  have hl : Real.log (x + Real.sqrt x) ≤ 2*Real.log x := by
    have h := Real.log_le_log (by positivity : 0 < x+Real.sqrt x)
      (show x+Real.sqrt x ≤ x^2 by nlinarith [sq_nonneg (x-2)])
    simpa [Real.log_pow] using h
  calc
    _ ≤ (2*Real.sqrt x)*(2*Real.log x) := mul_le_mul (by linarith) hl
      (Real.log_nonneg (by linarith)) (by positivity)
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left (show 4*Real.log x ≤ 0.02*(Real.log x)^2 by
        nlinarith [mul_nonneg (show 0 ≤ Real.log x-200 by linarith) (show 0 ≤ Real.log x by linarith)]) (Real.sqrt_nonneg x)
      linarith only [h]

theorem mangoldt_bound_of_finite [GeneralizedRiemannHypothesis] {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hq : 1 < q) (hprim : χ.IsPrimitive) {x C : ℝ} (hx : 0 < x) (hL : 200 ≤ Real.log x)
    (hD : ExplicitFirstDifference χ x (Real.sqrt x))
    (hfinite : ∀ F : Finset ℂ, (∀ ρ ∈ F, ρ.re = 1/2) →
      ∑ ρ ∈ F, ((analyticOrderAt χ.LFunction ρ).toNat:ℝ) * ‖zeroDifference ρ x (Real.sqrt x)‖ ≤
        C*Real.sqrt x*(Real.log x)^2) :
    ‖mangoldtCharacter χ x‖ ≤ (C+0.03)*Real.sqrt x*(Real.log x)^2 := by
  let Z := LZeros (LSeam_of hq hprim)
  let term := fun ρ : Z.carrier => (Z.mult ρ:ℂ)*zeroDifference ρ x (Real.sqrt x)
  obtain ⟨hS,R,hR,hRnorm⟩ := hD
  have hZ : ‖∑' ρ, term ρ‖ ≤ C*Real.sqrt x*(Real.log x)^2 :=
    (norm_tsum_le_tsum_norm hS).trans (zero_norm_tsum_of_finite χ hq hprim hfinite)
  have hquot := difference_to_mangoldt χ (show 1 ≤ x by linarith [Real.log_le_sub_one_of_pos hx]) (Real.sqrt_pos.mpr hx)
  have htrue := (norm_add_le (-(∑' ρ, term ρ)) R).trans (add_le_add (by simpa only [norm_neg] using hZ) hRnorm)
  change _ = -(∑' ρ, term ρ) + R at hR
  rw [←hR] at htrue
  have hd := norm_sub_le ((integratedCharacter χ (x+Real.sqrt x)-integratedCharacter χ x)/(Real.sqrt x:ℂ))
    (((integratedCharacter χ (x+Real.sqrt x)-integratedCharacter χ x)/(Real.sqrt x:ℂ))-mangoldtCharacter χ x)
  rw [sub_sub_cancel] at hd
  linarith only [hd,htrue,hquot,desmoothing_cost hx hL]

end
end ChenSections.DirichletWindowFormula
