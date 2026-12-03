import ChenSections.MiddleRevisedAbelBaseline
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.AbelSummation

namespace ChenSections.MiddleRevised

noncomputable section

open MeasureTheory

def reciprocalPrimeMass (left right : ℝ) : ℝ :=
  ∑ prime ∈ (Finset.Ioc ⌊left⌋₊ ⌊right⌋₊).filter Nat.Prime, 1 / (prime : ℝ)

theorem reciprocalPrimeMass_abel {left right : ℝ} (oneLt : 1 < left) (ordered : left ≤ right) :
    reciprocalPrimeMass left right = reciprocalKernel right * Chebyshev.theta right -
      reciprocalKernel left * Chebyshev.theta left -
        ∫ x in left..right, reciprocalKernelDerivative x * Chebyshev.theta x := by
  let coefficient (n : ℕ) : ℝ := if n.Prime then Real.log n else 0
  have thetaPrefix (x : ℝ) : ∑ n ∈ Finset.Icc 0 ⌊x⌋₊, coefficient n = Chebyshev.theta x := by
    rw [Chebyshev.theta_eq_sum_Icc, Finset.sum_filter]
  have derivative (t : ℝ) (ht : t ∈ Set.Icc left right) := reciprocalKernel_hasDerivAt t (oneLt.trans_le ht.1)
  have integrable : IntegrableOn (deriv reciprocalKernel) (Set.Icc left right) := by
    apply ContinuousOn.integrableOn_Icc
    apply ContinuousOn.congr (f := reciprocalKernelDerivative)
    · exact reciprocalKernelDerivative_continuousOn oneLt
    · intro t ht
      exact (derivative t ht).deriv
  have summation := sum_mul_eq_sub_sub_integral_mul coefficient (f := reciprocalKernel)
    (by linarith : 0 ≤ left) ordered (fun t ht => (derivative t ht).differentiableAt) integrable
  simp only [thetaPrefix] at summation
  calc
    _ = ∑ n ∈ Finset.Ioc ⌊left⌋₊ ⌊right⌋₊, reciprocalKernel n * coefficient n := by
      rw [reciprocalPrimeMass, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro n _
      by_cases prime : n.Prime
      · have logPos := Real.log_pos (by exact_mod_cast prime.one_lt : 1 < (n : ℝ))
        have nNe : (n : ℝ) ≠ 0 := by exact_mod_cast prime.ne_zero
        simp only [reciprocalKernel, coefficient, prime, ite_true]
        field_simp [logPos.ne', nNe]
      · simp [coefficient, prime]
    _ = _ := by
      rw [summation, intervalIntegral.integral_of_le ordered]
      congr 1
      apply setIntegral_congr_fun measurableSet_Ioc
      intro t ht
      change deriv reciprocalKernel t * Chebyshev.theta t =
        reciprocalKernelDerivative t * Chebyshev.theta t
      rw [(derivative t ⟨ht.1.le, ht.2⟩).deriv]

/-- The signed theta error accounts for the full discrepancy from the
continuous reciprocal-prime baseline. -/
theorem reciprocalPrimeMass_signed_defect {left right : ℝ} (oneLt : 1 < left) (ordered : left ≤ right) :
    reciprocalPrimeMass left right - (Real.log (Real.log right) - Real.log (Real.log left)) =
      reciprocalKernel right * (Chebyshev.theta right - right) -
        reciprocalKernel left * (Chebyshev.theta left - left) +
          ∫ x in left..right, -reciprocalKernelDerivative x * (Chebyshev.theta x - x) := by
  have continuousDerivative : ContinuousOn reciprocalKernelDerivative (Set.uIcc left right) :=
    Set.uIcc_of_le ordered ▸ reciprocalKernelDerivative_continuousOn oneLt
  have thetaIntegrable := (Chebyshev.theta_mono.intervalIntegrable (μ := volume) (a := left) (b := right))
    |>.continuousOn_mul continuousDerivative
  have selfIntegrable := (continuous_id.intervalIntegrable (μ := volume) left right)
    |>.continuousOn_mul continuousDerivative
  change IntervalIntegrable (fun x => reciprocalKernelDerivative x * x) volume left right at selfIntegrable
  have splitIntegral : (∫ x in left..right, -reciprocalKernelDerivative x * (Chebyshev.theta x - x)) =
      (∫ x in left..right, reciprocalKernelDerivative x * x) -
        (∫ x in left..right, reciprocalKernelDerivative x * Chebyshev.theta x) := by
    rw [← intervalIntegral.integral_sub selfIntegrable thetaIntegrable]
    apply intervalIntegral.integral_congr
    intro x _
    ring
  rw [reciprocalPrimeMass_abel oneLt ordered, splitIntegral, reciprocalKernel_baseline oneLt ordered]
  ring

#print axioms reciprocalPrimeMass_signed_defect

end

end ChenSections.MiddleRevised
