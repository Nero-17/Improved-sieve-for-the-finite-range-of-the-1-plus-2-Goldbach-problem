import ChenSections.LowerOrdinaryProofPrincipalBound

namespace ChenSections.LowerOrdinaryProof
open LowerArithmetic Manuscript PrimitiveCharacters UpperSupportProof
open scoped Classical
noncomputable section

/-- The individual lower-sieve estimate only for nonempty prime sets. -/
def nonprincipalLowerEstimate (N : ℕ) : Prop :=
  ∀ S ∈ (LowerOrdinary.firstCellSievePrimes N).powerset, S.Nonempty →
    ∀ χ ∈ primitiveFamily (headLevel S), ‖fullColumn N (headLevel S) χ‖ ≤
      Real.sqrt N*((50/193)*Real.log (headLevel S)-1/16) + 2

theorem lowerPrimitiveEstimate_of_nonprincipal (hpsi : IntegratedPsiBound) (N : ℕ)
    (hlo : 42.83 ≤ Real.log (N : ℝ))
    (h : nonprincipalLowerEstimate N) : lowerPrimitiveEstimate N := by
  intro S hS χ hχ
  by_cases he : S = ∅
  · subst S
    have hlevel : headLevel ∅ = 1 := by simp [headLevel]
    revert χ
    rw [hlevel]
    intro χ _
    convert principal_full_quadratic hpsi N
      (Nat.pos_of_ne_zero (by rintro rfl; norm_num at hlo)) hlo χ
      using 1 <;> norm_num
  · simpa [he] using h S hS (Finset.nonempty_iff_ne_empty.mpr he) χ hχ

end
end ChenSections.LowerOrdinaryProof
