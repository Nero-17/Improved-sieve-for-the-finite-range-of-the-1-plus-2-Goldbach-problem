import ChenSections.IntegratedZetaPerronFormula
import ChenSections.UpperBranchComplete
import Mathlib.Tactic.Linarith

namespace UnifiedSievePilot

/-- Handoff at `log N = 4600` via the companion paper's half-line theorem. -/
theorem representation_of_log_ge_4600
    (grh : ChenSections.GeneralizedRiemannHypothesis)
    (N : ℕ) (even : Even N) (lower : 4600 ≤ Real.log (N : ℝ)) :
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + q) ∨
    (∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ q ≠ r ∧ N = p + q * r) := by
  letI : ChenSections.GeneralizedRiemannHypothesis := grh
  have countBound : ChenSections.Manuscript.UpperProposition :=
    ChenSections.UpperBranchComplete.upper_proposition_of_integrated_psi
      ChenSections.IntegratedZetaPerron.integrated_psi_bound
  obtain ⟨p, m, sum, prime, second⟩ :=
    ChenSections.Manuscript.representation_of_upper countBound N even lower
  rcases second with secondPrime | ⟨q, r, qPrime, rPrime, distinct, product⟩
  · exact Or.inl ⟨p, m, prime, secondPrime, sum⟩
  · exact Or.inr ⟨p, q, r, prime, qPrime, rPrime, distinct, sum.trans (congrArg (p + ·) product)⟩

end UnifiedSievePilot

#print axioms UnifiedSievePilot.representation_of_log_ge_4600
