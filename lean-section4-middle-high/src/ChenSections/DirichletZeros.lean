import ChenSections.GRHHypotheses
import ChenSections.SharedAnalysis

/-! Actual zeros of Dirichlet L-functions in the critical strip. The
multiplicity index in the sum may repeat a zero. Its precise Hadamard
identity is an explicit premise of the summed estimate. -/
namespace ChenSections.DirichletZeros

theorem primitive_zero_mellin_bound [GeneralizedRiemannHypothesis] {f : ℕ} [NeZero f] (χ : DirichletCharacter ℂ f)
    (hprimitive : χ.IsPrimitive) {ρ : ℂ} (hleft : 0 < ρ.re) (hright : ρ.re < 1)
    (hzero : χ.LFunction ρ = 0) :
    1 / ‖(ρ + 1) * (ρ + 2)‖ ≤ (100 / 193 : ℝ) * ((((243 / 100 : ℝ) : ℂ) - ρ)⁻¹).re :=
  SharedAnalysis.complexMellinPoissonComparison
    (GeneralizedRiemannHypothesis.primitive_zero_on_line f χ hprimitive ρ hleft hright hzero)

theorem primitive_zero_mass [GeneralizedRiemannHypothesis] {f : ℕ} [NeZero f] (χ : DirichletCharacter ℂ f)
    (hprimitive : χ.IsPrimitive) {ι : Type*} (zeros : ι → ℂ)
    (hzeros : ∀ i, 0 < (zeros i).re ∧ (zeros i).re < 1 ∧ χ.LFunction (zeros i) = 0)
    {archimedean euler poleIndicator : ℝ} (hpole : 0 ≤ poleIndicator)
    (hhadamard : HasSum
      (fun i => (100 / 193 : ℝ) * ((((243 / 100 : ℝ) : ℂ) - zeros i)⁻¹).re)
      ((Real.log f / 2 + archimedean + euler +
        poleIndicator * (1 / (243 / 100) + 1 / ((243 / 100) - 1))) / (193 / 100)))
    (harch : archimedean ≤ (1 / 2 : ℝ) * Real.log (343 / 628) - 1 / (2 * (343 / 100)))
    (heuler : euler ≤ SharedAnalysis.eulerComparisonQuotient) :
    Summable (fun i => 1 / ‖(zeros i + 1) * (zeros i + 2)‖) ∧
      (∑' i, 1 / ‖(zeros i + 1) * (zeros i + 2)‖) ≤
        (50 / 193 : ℝ) * Real.log f - 1/16 + 3/5 * poleIndicator :=
  SharedAnalysis.ordinaryQuadraticZeroMass zeros (fun i =>
    GeneralizedRiemannHypothesis.primitive_zero_on_line f χ hprimitive (zeros i)
      (hzeros i).1 (hzeros i).2.1 (hzeros i).2.2) hpole hhadamard harch heuler

theorem zeta_zero_critical_line [GeneralizedRiemannHypothesis] (ρ : ℂ) (hzero : riemannZeta ρ = 0)
    (hnontrivial : ¬ ∃ n : ℕ, ρ = -2 * ((n : ℂ) + 1)) (hpole : ρ ≠ 1) :
    ρ.re = 1/2 :=
  GeneralizedRiemannHypothesis.riemann ρ hzero hnontrivial hpole

end ChenSections.DirichletZeros
