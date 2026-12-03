import SprintCentralOrdinaryEarlyOtherCharges
import SprintCentralSieveDistribution

namespace UnifiedSievePilot

open Set Real

noncomputable section

def centralEarlyOrdinaryAPEnvelope (length : ℝ) : ℝ :=
  0.0000092 + centralEarlyRankFiveCharge length + centralEarlyPairEnvelope length +
    0.001171 * (90 / length)^3 *
      exp (-(((centralEarlyTestedSlope - 21 / 80 : ℚ) : ℝ) / 3) * (length - 90)) +
    centralEarlyTailCharge length + 0.000746 * exp (-0.14 * (length - 90))

theorem centralEarlyTailCharge_convex :
    ConvexOn ℝ (Icc (90 : ℝ) 108) centralEarlyTailCharge := by
  refine ⟨convex_Icc _ _, ?_⟩
  intro x hx y hy a b aNN bNN weights
  let baseline := centralEarlyHarmonicEnvelope 90 - (tailLastPrimeReciprocalPrefix 251 : ℝ)
  have formula (length : ℝ) :
      cosh (centralEarlyHarmonicEnvelope length - (tailLastPrimeReciprocalPrefix 251 : ℝ)) =
        (exp baseline * exp (-(-1 / 94 : ℝ) * (length - 90)) +
          exp (-baseline) * exp (-(1 / 94 : ℝ) * (length - 90))) / 2 := by
    have split :
        centralEarlyHarmonicEnvelope length - (tailLastPrimeReciprocalPrefix 251 : ℝ) =
          baseline + (length - 90) / 94 := by unfold baseline centralEarlyHarmonicEnvelope; ring
    rw [Real.cosh_eq, split, exp_add, neg_add, exp_add]
    congr 2 <;> ring_nf
  have forward := (centralEarly_exponential_convex (rate := -1 / 94)).2 hx hy aNN bNN weights
  have backward := (centralEarly_exponential_convex (rate := 1 / 94)).2 hx hy aNN bNN weights
  simp only [smul_eq_mul] at forward backward ⊢
  unfold centralEarlyTailCharge
  rw [formula (a * x + b * y), formula x, formula y]
  have tailFactorNonnegative : 0 ≤ (224.585 : ℝ) * 0.0001455 * (centralEarlyTailDensity : ℝ) / 2 := by
    norm_num [centralEarlyTailDensity, centralEarlyTailSupport, centralEarlyFrozenCutoff]
  have f := mul_le_mul_of_nonneg_left forward
    (mul_nonneg tailFactorNonnegative (exp_pos baseline).le)
  have g := mul_le_mul_of_nonneg_left backward
    (mul_nonneg tailFactorNonnegative (exp_pos (-baseline)).le)
  have constant :
      (a + b - 1) * ((224.585 : ℝ) * 0.0001455 *
        (exp ((-centralEarlyTailSupport * 45 : ℚ) : ℝ) - (centralEarlyTailDensity : ℝ))) = 0 := by
    rw [weights, sub_self, zero_mul]
  nlinarith only [f, g, constant]

theorem centralEarlyOrdinaryAPEnvelope_convex :
    ConvexOn ℝ (Icc (90 : ℝ) 108) centralEarlyOrdinaryAPEnvelope := by
  refine ⟨convex_Icc _ _, ?_⟩
  intro x hx y hy a b aNN bNN weights
  have rankFive := centralEarlyRankFiveCharge_convex.2 hx hy aNN bNN weights
  have pair := centralEarlyPairEnvelope_convex.2 hx hy aNN bNN weights
  have single := (centralEarly_singleDecay_convex
    (rate := (((centralEarlyTestedSlope - 21 / 80 : ℚ) : ℝ) / 3))
    (by norm_num [centralEarlyTestedSlope])).2 hx hy aNN bNN weights
  have tail := centralEarlyTailCharge_convex.2 hx hy aNN bNN weights
  have residual := (centralEarly_exponential_convex (rate := 0.14)).2 hx hy aNN bNN weights
  simp only [smul_eq_mul] at rankFive pair single tail residual ⊢
  unfold centralEarlyOrdinaryAPEnvelope
  nlinarith only [rankFive, pair, single, tail, residual, weights]

theorem centralEarlyOrdinaryAPEnvelope_at90 :
    centralEarlyOrdinaryAPEnvelope 90 ≤ 0.00908610 := by
  unfold centralEarlyOrdinaryAPEnvelope
  norm_num
  linarith only [centralEarlyRankFiveCharge_at90, centralEarlyPairEnvelope_at90, centralEarlyTailCharge_at90]

theorem centralEarlyOrdinaryAPEnvelope_at108 :
    centralEarlyOrdinaryAPEnvelope 108 ≤ 0.01217801 := by
  unfold centralEarlyOrdinaryAPEnvelope
  have single := centralEarlySingleDecay_at108
  have residual := centralEarlyResidualDecay_at108
  linarith only [centralEarlyRankFiveCharge_at108, centralEarlyPairEnvelope_at108, centralEarlyTailCharge_at108, single, residual]

theorem centralEarlyOrdinaryAPEnvelope_le {length : ℝ} (lower : 90 ≤ length) (upper : length ≤ 108) :
    centralEarlyOrdinaryAPEnvelope length - 0.00205567 ≤ centralDistributionPrice length :=
  central_distribution_of_convex centralEarlyOrdinaryAPEnvelope_convex centralEarlyOrdinaryAPEnvelope_at90
    centralEarlyOrdinaryAPEnvelope_at108 lower upper

#print axioms centralEarlyOrdinaryAPEnvelope_le

end
end UnifiedSievePilot
