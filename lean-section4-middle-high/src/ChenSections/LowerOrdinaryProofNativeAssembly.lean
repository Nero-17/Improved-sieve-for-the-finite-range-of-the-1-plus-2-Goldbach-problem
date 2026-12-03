import ChenSections.GRHHypotheses
import ChenSections.LowerOrdinaryProofHadamardInput
import ChenSections.LowerOrdinaryProofWindowEstimate
import ChenSections.LowerRowProofEulerCoarse

namespace ChenSections.LowerOrdinaryProof
open DirichletWindowFormula LowerRowProof Manuscript LowerArithmetic Complex Zeta23 Zeta23.ThmE
open scoped Classical
noncomputable section

/-- Ordinary score from the native Poisson trace at the single height 2.43
and the absolute Euler bound at 2 and 3 for the opposite character. -/
theorem ordinaryPrimeScore_of_native_trace [GeneralizedRiemannHypothesis] (hpsi : UpperSupportProof.IntegratedPsiBound) (N : ℕ) (he : Even N)
    (hlo : 42.83 ≤ Real.log (N : ℝ)) (hhi : Real.log (N : ℝ) ≤ 43)
    (hPoisson : ∀ (f : ℕ) [NeZero f] (hf : 1<f) (χ : DirichletCharacter ℂ f) (hp : χ.IsPrimitive),
      let Z := LZeros (LSeam_of hf hp)
      HasSum (fun ρ:Z.carrier => (Z.mult ρ:ℝ) * ((100/193)*((((243/100:ℝ):ℂ)-(ρ:ℂ))⁻¹).re))
        ((Real.log f/2+outerArchimedeanTerm χ+(logDeriv χ.LFunction 2.43).re)/1.93)) :
    0.19019*(((N : ℝ)/6)*lowerProduct N) < ordinaryPrimeScore N := by
  apply ordinaryPrimeScore_of_integrated_and_hadamard hpsi N he hlo hhi
  intro f _ hf hlog χ hp
  have h2 := (individual_logDeriv_norm_le_four χ⁻¹ (s:=2) (by norm_num)).trans (by norm_num : (4:ℝ)≤1000)
  have h3 := (individual_logDeriv_norm_le_four χ⁻¹ (s:=3) (by norm_num)).trans (by norm_num : (4:ℝ)≤1000)
  exact primitive_quadratic_native χ hf hp (ne_one_of_primitive hf hp) hlo hlog h2 h3 (hPoisson f hf χ hp)

end
end ChenSections.LowerOrdinaryProof
