import ChenSections.GRHHypotheses
import ChenSections.LowerOrdinaryProofWindowArch
import ChenSections.LowerOrdinaryProofWindowMass

namespace ChenSections.LowerOrdinaryProof
open DirichletWindowFormula LowerRowProof Complex Zeta23 Zeta23.ThmE
open scoped Classical
noncomputable section

theorem primitive_quadratic_native [GeneralizedRiemannHypothesis] {f N : ℕ} [NeZero f] (χ : DirichletCharacter ℂ f)
    (hf : 1<f) (hp : χ.IsPrimitive) (hnon : χ≠1)
    (hlo : 42.83≤Real.log (N:ℝ)) (hlog : Real.log (f:ℝ)≤1000)
    (h2 : ‖logDeriv χ⁻¹.LFunction 2‖≤1000) (h3 : ‖logDeriv χ⁻¹.LFunction 3‖≤1000)
    (htrace : let Z := LZeros (LSeam_of hf hp)
      HasSum (fun ρ:Z.carrier => (Z.mult ρ:ℝ) * ((100/193)*((((243/100:ℝ):ℂ)-(ρ:ℂ))⁻¹).re))
        ((Real.log f/2+outerArchimedeanTerm χ+(logDeriv χ.LFunction 2.43).re)/1.93)) :
    primitiveHadamardColumnBound N f χ := by
  let Z := LZeros (LSeam_of hf hp)
  let A := spectralArch (parity χ) f (oneSided (3/2) N)
  let S := ∑' ρ : Z.carrier, (Z.mult ρ:ℂ)*((N:ℂ)^((ρ:ℂ)+2)/(((ρ:ℂ)+1)*(ρ+2)))
  let E := (N:ℂ)*(-logDeriv χ⁻¹.LFunction 2) - (-logDeriv χ⁻¹.LFunction 3)
  let B := (Real.log f/2+outerArchimedeanTerm χ+(logDeriv χ.LFunction 2.43).re)/1.93
  have hN := Nat.pos_of_ne_zero (show N≠0 by rintro rfl; norm_num at hlo)
  have hnpos : 0<(N:ℝ) := Nat.cast_pos.mpr hN
  have hsize : 4096≤(N:ℝ) := by
    by_contra! h
    have hc := Real.log_lt_log hnpos h
    rw [show (4096:ℝ)=2^12 by norm_num,Real.log_pow] at hc
    norm_num at hc
    linarith [Real.log_two_lt_d9]
  have hE : ‖E‖ ≤ (N:ℝ)*1000+1000 := by
    apply (norm_sub_le ..).trans
    rw [norm_mul,Complex.norm_natCast,norm_neg,norm_neg]
    exact add_le_add (mul_le_mul_of_nonneg_left h2 hnpos.le) h3
  have hA : ‖A‖ ≤ (N:ℝ)^2+1018*N :=
    quadratic_spectralArch_le (by exact_mod_cast hN) (by omega) hlog (parity_le_one' χ)
  have hS : ‖S‖ ≤ ((N:ℝ)^2*Real.sqrt N)*B := quadratic_zero_trace_bound χ hf hp hN B htrace
  have hF : (N:ℂ)^2*fullColumn N f χ = A-S-E := quadratic_dirichlet_formula χ hf hp hnon hN
  have hnorm := congrArg norm hF
  rw [norm_mul,norm_pow,Complex.norm_natCast] at hnorm
  have htri := (norm_sub_le (A-S) E).trans (add_le_add (norm_sub_le A S) (le_rfl : ‖E‖ ≤ ‖E‖))
  unfold primitiveHadamardColumnBound
  simp only [ite_eq_right hf.ne',sub_zero,add_zero]
  change ‖fullColumn N f χ‖ ≤ Real.sqrt N * B+2
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hnpos)
  rw [hnorm]
  have hres : 2018*(N:ℝ)+1000 ≤ (N:ℝ)^2 := by
    nlinarith only [mul_nonneg (show 0≤(N:ℝ)-4096 by linarith) hnpos.le,hsize]
  nlinarith only [htri,hS,hA,hE,hres]

end
end ChenSections.LowerOrdinaryProof
