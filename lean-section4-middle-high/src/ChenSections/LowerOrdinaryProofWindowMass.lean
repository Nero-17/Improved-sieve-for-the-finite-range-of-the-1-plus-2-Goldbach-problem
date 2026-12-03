import ChenSections.GRHHypotheses
import ChenSections.LowerOrdinaryProofWindowFormula
import ChenSections.LowerRowProofEulerAssembly
import ChenSections.SharedAnalysis

namespace ChenSections.LowerOrdinaryProof
open DirichletWindowFormula LowerRowProof Complex Zeta23 Zeta23.ThmE
open scoped Classical
noncomputable section

theorem quadratic_zero_norm {N : ℕ} (hN : 0<N) {ρ:ℂ} (hc : ρ.re=1/2) :
    ‖(N:ℂ)^(ρ+2)/((ρ+1)*(ρ+2))‖ =
      (N:ℝ)^2*Real.sqrt N * (1/‖(ρ+1)*(ρ+2)‖) := by
  have hx : 0 < (N:ℝ) := by exact_mod_cast hN
  have hbase : (N:ℂ) = ((N:ℝ):ℂ) := by simp
  rw [norm_div,hbase,Complex.norm_cpow_eq_rpow_re_of_pos hx,Complex.add_re,hc,
    show (2:ℂ).re=(2:ℝ) by norm_num, Real.rpow_add hx, Real.rpow_two,← Real.sqrt_eq_rpow]
  ring

/-- Multiplicities are retained in both the quadratic transform and the
positive Poisson trace. -/
theorem quadratic_zero_trace_bound [GeneralizedRiemannHypothesis] {f N : ℕ} [NeZero f] (χ : DirichletCharacter ℂ f)
    (hf : 1<f) (hp : χ.IsPrimitive) (hN : 0<N) (B : ℝ)
    (htrace : let Z := LZeros (LSeam_of hf hp)
      HasSum (fun ρ:Z.carrier => (Z.mult ρ:ℝ) *
        ((100/193)*((((243/100:ℝ):ℂ)-(ρ:ℂ))⁻¹).re)) B) :
    let Z := LZeros (LSeam_of hf hp)
    ‖∑' ρ : Z.carrier, (Z.mult ρ:ℂ) * ((N:ℂ)^((ρ:ℂ)+2)/(((ρ:ℂ)+1)*(ρ+2)))‖ ≤
      ((N:ℝ)^2*Real.sqrt N)*B := by
  let Z := LZeros (LSeam_of hf hp)
  let F (ρ : Z.carrier) := (Z.mult ρ:ℂ) * ((N:ℂ)^((ρ:ℂ)+2)/(((ρ:ℂ)+1)*(ρ+2)))
  let W (ρ : Z.carrier) : ℝ := (Z.mult ρ:ℝ) * ((100/193)*((((243/100:ℝ):ℂ)-(ρ:ℂ))⁻¹).re)
  change HasSum W B at htrace
  have hM := htrace.mul_left ((N:ℝ)^2*Real.sqrt N)
  have hpoint (ρ : Z.carrier) : ‖F ρ‖ ≤ ((N:ℝ)^2*Real.sqrt N)*W ρ := by
    have hcrit := GeneralizedRiemannHypothesis.primitive_zero_on_line f χ hp ρ ρ.prop.2.1 ρ.prop.2.2 ρ.prop.1
    have ht := SharedAnalysis.complexMellinPoissonComparison hcrit
    dsimp only [F]
    rw [norm_mul,Complex.norm_natCast,quadratic_zero_norm hN hcrit]
    dsimp only [W]
    rw [← mul_assoc,mul_comm (Z.mult ρ:ℝ),mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg _)) (by positivity)
  have hs : Summable (fun ρ => ‖F ρ‖) := Summable.of_nonneg_of_le (fun ρ => norm_nonneg _) hpoint hM.summable
  exact (norm_tsum_le_tsum_norm hs).trans ((hs.tsum_le_tsum hpoint hM.summable).trans_eq hM.tsum_eq)

end
end ChenSections.LowerOrdinaryProof
