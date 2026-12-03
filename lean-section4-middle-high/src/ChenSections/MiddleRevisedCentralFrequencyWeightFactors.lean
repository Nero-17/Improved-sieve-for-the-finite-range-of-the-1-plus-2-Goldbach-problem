import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic

namespace ChenSections.MiddleRevised

open Real Set

noncomputable section

/-- The exponential tilt in the two conductor ranges. -/
def commonFrequencyConductorTau : ℝ := 1 / (99 * log 101)

def commonFrequencyTailWeight (conductorProduct length : ℝ) : ℝ :=
  (conductorProduct * exp (- (commonFrequencyConductorTau * length))) ^ (2 / 3 : ℝ)

theorem commonFrequency_tail_weight_pos {conductorProduct length : ℝ} (productPos : 0 < conductorProduct) :
    0 < commonFrequencyTailWeight conductorProduct length :=
  rpow_pos_of_pos (mul_pos productPos (exp_pos _)) _

/-- The product from the Selberg deletions cancels the square root of the three density factors. -/
theorem commonFrequency_tail_weight_normalization {conductorProduct length : ℝ} (productPos : 0 < conductorProduct) :
    conductorProduct / sqrt (commonFrequencyTailWeight conductorProduct length ^ 3) =
      exp (commonFrequencyConductorTau * length) := by
  let base := conductorProduct * exp (-(commonFrequencyConductorTau * length))
  have basePos : 0 < base := mul_pos productPos (exp_pos _)
  have weightPos : 0 < commonFrequencyTailWeight conductorProduct length := commonFrequency_tail_weight_pos productPos
  have cubeRoot : sqrt (commonFrequencyTailWeight conductorProduct length ^ 3) = base := by
    rw [sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul weightPos.le]
    norm_num only [Nat.cast_ofNat, show (3 : ℝ) * (1 / 2) = 3 / 2 by norm_num]
    change (base ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ) = base
    rw [← Real.rpow_mul basePos.le]
    norm_num
  rw [cubeRoot]
  unfold base
  rw [exp_neg]
  field_simp [productPos.ne', (exp_pos (commonFrequencyConductorTau * length)).ne']

/-- The normalized high-conductor factor after combining the two squared sums. -/
theorem commonFrequency_normalize_square_root {conductorProduct length R bound : ℝ}
    (productPos : 0 < conductorProduct) :
    conductorProduct * sqrt ((R ^ 4 / commonFrequencyTailWeight conductorProduct length ^ 3) * bound) =
      R ^ 2 * exp (commonFrequencyConductorTau * length) * sqrt bound := by
  have weightPos := commonFrequency_tail_weight_pos (length := length) productPos
  have scaleNonneg : 0 ≤ R ^ 4 / commonFrequencyTailWeight conductorProduct length ^ 3 := by positivity
  have sqrtPower : sqrt (R ^ 4) = R ^ 2 := by
    rw [show R ^ 4 = (R ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg R)]
  rw [Real.sqrt_mul scaleNonneg, Real.sqrt_div (by positivity : 0 ≤ R ^ 4), sqrtPower]
  calc
    _ = R ^ 2 * (conductorProduct / sqrt (commonFrequencyTailWeight conductorProduct length ^ 3)) * sqrt bound := by ring
    _ = _ := by rw [commonFrequency_tail_weight_normalization productPos]

private theorem commonFrequency_exp_neg_lower_cubic {x : ℝ} (xNonneg : 0 ≤ x) :
    1 - x + x ^ 2 / 2 - x ^ 3 / 6 ≤ exp (-x) := by
  let first (t : ℝ) := 1 - t + t ^ 2 / 2 - exp (-t)
  let remainder (t : ℝ) := exp (-t) - (1 - t + t ^ 2 / 2 - t ^ 3 / 6)
  have firstDerivative (t : ℝ) : HasDerivAt first (t - 1 + exp (-t)) t := by
    have identifier := hasDerivAt_id' t
    convert (((identifier.const_sub 1).add ((identifier.pow 2).div_const 2)).sub identifier.neg.exp) using 1 <;>
      (try simp only [first, Pi.neg_apply, id_eq, pow_one]) <;> ring
  have firstMono : MonotoneOn first (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · unfold first
      fun_prop
    · intro t _
      exact (firstDerivative t).differentiableAt.differentiableWithinAt
    · intro t _
      rw [(firstDerivative t).deriv]
      linarith only [add_one_le_exp (-t)]
  have firstNonneg (t : ℝ) (nonnegative : 0 ≤ t) : 0 ≤ first t := by
    have comparison := firstMono (mem_Ici.mpr le_rfl) (mem_Ici.mpr nonnegative) nonnegative
    simpa [first] using comparison
  have remainderDerivative (t : ℝ) : HasDerivAt remainder (first t) t := by
    have identifier := hasDerivAt_id' t
    convert (identifier.neg.exp.sub (((identifier.const_sub 1).add ((identifier.pow 2).div_const 2)).sub
      ((identifier.pow 3).div_const 6))) using 1 <;>
      (try simp only [first, remainder, Pi.neg_apply, id_eq, pow_one]) <;> ring
  have remainderMono : MonotoneOn remainder (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · unfold remainder
      fun_prop
    · intro t _
      exact (remainderDerivative t).differentiableAt.differentiableWithinAt
    · intro t member
      rw [(remainderDerivative t).deriv]
      exact firstNonneg t (mem_Ici.mp (interior_subset member))
  have comparison := remainderMono (mem_Ici.mpr le_rfl) (mem_Ici.mpr xNonneg) xNonneg
  have nonneg : 0 ≤ remainder x := by simpa [remainder] using comparison
  exact sub_nonneg.mp nonneg

/-- The density left by the pairwise inclusion--exclusion step absorbs the tilt. -/
theorem commonFrequency_weighted_bonferroni_density {sigma W : ℝ} (sigmaNonneg : 0 ≤ sigma)
    (sigmaUpper : sigma ≤ 2 / 3) (weightUpper : W ≤ exp (22 * sigma / 27)) :
    W * (1 - sigma + sigma ^ 2 / 2) ≤ 1 := by
  have sigmaSquared : sigma ^ 2 ≤ (2 / 3 : ℝ) ^ 2 := pow_le_pow_left₀ sigmaNonneg sigmaUpper 2
  have factor : 0 ≤ 1 - 22 / 27 - (1 - (22 / 27 : ℝ) ^ 2) * sigma / 2 - (22 / 27 : ℝ) ^ 3 * sigma ^ 2 / 6 := by
    nlinarith only [sigmaUpper, sigmaSquared]
  have product := mul_nonneg sigmaNonneg factor
  have exponential := commonFrequency_exp_neg_lower_cubic (x := 22 * sigma / 27) (by positivity)
  have densityLe : 1 - sigma + sigma ^ 2 / 2 ≤ exp (-(22 * sigma / 27)) := by
    nlinarith only [product, exponential]
  have densityNonneg : 0 ≤ 1 - sigma + sigma ^ 2 / 2 := by nlinarith only [sigmaUpper, sq_nonneg sigma]
  calc
    _ ≤ exp (22 * sigma / 27) * (1 - sigma + sigma ^ 2 / 2) :=
      mul_le_mul_of_nonneg_right weightUpper densityNonneg
    _ ≤ exp (22 * sigma / 27) * exp (-(22 * sigma / 27)) :=
      mul_le_mul_of_nonneg_left densityLe (exp_pos _).le
    _ = _ := by rw [← exp_add, add_neg_cancel, exp_zero]

/-- The entire (W) factor in the short length term is absorbed by three harmonic sums. -/
theorem commonFrequency_weighted_harmonic_cube {sigma W harmonicN harmonicR : ℝ} (sigmaNonneg : 0 ≤ sigma)
    (harmonicNNonneg : 0 ≤ harmonicN) (harmonicRNonneg : 0 ≤ harmonicR)
    (weightUpper : W ≤ exp (22 * sigma / 27))
    (harmonicBound : harmonicN ≤ harmonicR * (1 - 5 * sigma / 12)) :
    W * harmonicN ^ 3 ≤ harmonicR ^ 3 := by
  have exponentialBound : (1 - 5 * sigma / 12) ≤ exp (-(5 * sigma / 12)) := by
    linarith only [add_one_le_exp (-(5 * sigma / 12))]
  have powerBound : harmonicN ^ 3 ≤ (harmonicR * exp (-(5 * sigma / 12))) ^ 3 :=
    pow_le_pow_left₀ harmonicNNonneg (harmonicBound.trans (mul_le_mul_of_nonneg_left exponentialBound harmonicRNonneg)) 3
  calc
    _ ≤ exp (22 * sigma / 27) * (harmonicR * exp (-(5 * sigma / 12))) ^ 3 :=
      mul_le_mul weightUpper powerBound (by positivity) (exp_pos _).le
    _ = harmonicR ^ 3 * exp ((22 / 27 - 5 / 4) * sigma) := by
      rw [mul_pow, ← Real.exp_nat_mul]
      rw [mul_left_comm (exp (22 * sigma / 27)), ← exp_add]
      congr 2
      push_cast
      ring
    _ ≤ harmonicR ^ 3 := by
      nth_rw 2 [← mul_one (harmonicR ^ 3)]
      exact mul_le_mul_of_nonneg_left (exp_le_one_iff.mpr (by linarith only [sigmaNonneg])) (by positivity)

#print axioms commonFrequency_tail_weight_normalization
#print axioms commonFrequency_normalize_square_root
#print axioms commonFrequency_weighted_bonferroni_density
#print axioms commonFrequency_weighted_harmonic_cube

end

end ChenSections.MiddleRevised
