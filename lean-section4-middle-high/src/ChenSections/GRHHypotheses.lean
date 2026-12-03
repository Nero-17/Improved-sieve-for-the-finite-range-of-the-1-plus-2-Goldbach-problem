import Mathlib.NumberTheory.LSeries.DirichletContinuation

namespace ChenSections

/-- The hypotheses used in the two sieve sections: Mathlib's formulation of RH
and GRH for primitive Dirichlet L-functions in the open critical strip. -/
class GeneralizedRiemannHypothesis : Prop where
  riemann : RiemannHypothesis
  primitive_zero_on_line (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
      (hprimitive : χ.IsPrimitive) (ρ : ℂ) (hleft : 0 < ρ.re) (hright : ρ.re < 1)
      (hzero : χ.LFunction ρ = 0) : ρ.re = 1/2

end ChenSections
