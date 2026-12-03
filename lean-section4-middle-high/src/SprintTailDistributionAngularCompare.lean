import SprintTailDistributionLogCount
import SprintTailHyperbolic

namespace UnifiedSievePilot

open Real Finset

noncomputable section

private theorem tailCoshRemainder_mono : MonotoneOn sprintTailCoshRemainder (Set.Ici 0) := by
  have derivative (x : ℝ) : HasDerivAt sprintTailCoshRemainder (sinh x - x) x := by
    have polynomial : HasDerivAt (fun y : ℝ => y^2 / 2) x x := by
      convert ((hasDerivAt_id x).pow 2).div_const 2 using 1 <;> simp [id] <;> ring
    exact ((hasDerivAt_cosh x).sub_const 1).sub polynomial
  apply StrictMonoOn.monotoneOn
  apply strictMonoOn_of_deriv_pos (convex_Ici _)
  · exact fun x _ => (derivative x).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    rw [(derivative x).deriv]
    exact sub_pos.mpr (self_lt_sinh_iff.mpr hx)

private theorem tailCosh_mono : MonotoneOn cosh (Set.Ici 0) := by
  apply StrictMonoOn.monotoneOn
  apply strictMonoOn_of_deriv_pos (convex_Ici _)
  · exact fun x _ => (hasDerivAt_cosh x).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    rw [(hasDerivAt_cosh x).deriv]
    exact lt_trans (show 0 < x from hx) (self_lt_sinh_iff.mpr hx)

/-- Even residual words of rank at least four under a harmonic prefix cap. -/
theorem tail_even_four_angular_le (primes : Finset ℕ) {cap : ℝ}
    (harmonic : (∑ p ∈ primes, 1 / (p : ℝ)) ≤ cap) :
    (∑ block ∈ tailEvenProducts primes 2, 1 / (∏ p ∈ block, (p : ℝ))) ≤
      sprintTailCoshRemainder cap := by
  have nonnegative : 0 ≤ ∑ p ∈ primes, 1 / (p : ℝ) := sum_nonneg (fun _ _ => by positivity)
  exact (tail_even_products_reciprocal_le_cosh primes).trans
    (tailCoshRemainder_mono nonnegative (nonnegative.trans harmonic) harmonic)

/-- Even residual words of rank at least two under a harmonic prefix cap. -/
theorem tail_even_two_angular_le (primes : Finset ℕ) {cap : ℝ}
    (harmonic : (∑ p ∈ primes, 1 / (p : ℝ)) ≤ cap) :
    (∑ block ∈ tailEvenProducts primes 1, 1 / (∏ p ∈ block, (p : ℝ))) ≤ cosh cap - 1 := by
  have nonnegative : 0 ≤ ∑ p ∈ primes, 1 / (p : ℝ) := sum_nonneg (fun _ _ => by positivity)
  exact (tail_even_two_products_reciprocal_le_cosh primes).trans
    (sub_le_sub_right (tailCosh_mono nonnegative (nonnegative.trans harmonic) harmonic) 1)

#print axioms tail_even_four_angular_le
#print axioms tail_even_two_angular_le

end

end UnifiedSievePilot
