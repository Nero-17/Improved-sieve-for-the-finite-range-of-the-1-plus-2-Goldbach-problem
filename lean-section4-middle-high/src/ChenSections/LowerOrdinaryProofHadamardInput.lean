import ChenSections.LowerOrdinaryProofLevels

namespace ChenSections.LowerOrdinaryProof
open LowerRowProof UpperSupportProof Manuscript LowerArithmetic
open scoped Classical
noncomputable section

theorem sharp_principal_of_integrated (hpsi : IntegratedPsiBound) (N : ℕ) (hlo : 42.83≤Real.log (N:ℝ)) :
    ‖fullColumn N 1 1 - (N:ℂ)/6‖ ≤ 0.3*Real.sqrt N+1 := by
  have hN := Nat.pos_of_ne_zero (show N≠0 by rintro rfl; norm_num at hlo)
  have h := principal_quadratic_from_ramp hN (ramp_deviation_first_cell hpsi hN hlo)
  have hcast : fullColumn N 1 1 - (N : ℂ)/6 =
      (((∑ n ∈ Finset.range N, mangoldtWeight N n) - (N : ℝ)/6 : ℝ) : ℂ) := by
    rw [full_column_level_one]; push_cast; rfl
  rw [hcast,Complex.norm_real,Real.norm_eq_abs]
  convert h using 1 <;> norm_num

theorem ordinaryPrimeScore_of_integrated_and_hadamard (hpsi : IntegratedPsiBound) (N : ℕ) (he : Even N)
    (hlo : 42.83 ≤ Real.log (N : ℝ)) (hhi : Real.log (N : ℝ) ≤ 43)
    (hcolumn : ∀ (f : ℕ) [NeZero f], 1<f → Real.log (f:ℝ) ≤ 1000 →
      ∀ χ : DirichletCharacter ℂ f, χ.IsPrimitive → primitiveHadamardColumnBound N f χ) :
    0.19019*(((N : ℝ)/6)*lowerProduct N) < ordinaryPrimeScore N :=
  ordinaryPrimeScore_of_quadratic_estimates N he hlo hhi
    (lowerPrimitiveEstimate_of_nonprincipal hpsi N hlo (nonprincipalLower_of_hadamard N hcolumn))
    (outerPrimitive_of_hadamard N (sharp_principal_of_integrated hpsi N hlo) hcolumn)

end
end ChenSections.LowerOrdinaryProof
