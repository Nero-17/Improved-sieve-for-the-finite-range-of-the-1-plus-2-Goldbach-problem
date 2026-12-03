import SprintCentralOrdinaryEarlyPhysicalFibers
import SprintCentralOrdinaryEarlyPrimeCount
import SprintCentralOrdinarySingletonActualMarked
import SprintCentralOrdinaryTriplePairs
import Batteries.Tactic.OpenPrivate

namespace UnifiedSievePilot

open Real Finset ChenSections MeasureTheory
open scoped Classical BigOperators

open private centralOrdinary_primeEnvelope_antitone from SprintCentralOrdinaryTriplePairs

noncomputable section

def centralEarlySingletonEffective : ℝ := (19 / 40) / 0.9963
def centralEarlySingletonWidth (length : ℝ) : ℝ := (centralEarlySingletonEffective - 21 / 80) * length / 3

theorem centralEarly_single_width_bound {length : ℝ} (lower : 90 ≤ length) :
    6.4 ≤ centralEarlySingletonWidth length := by
  unfold centralEarlySingletonWidth centralEarlySingletonEffective
  linarith only [lower]

theorem centralEarly_single_exp_ge500 {width : ℝ} (large : 6.4 ≤ width) : 500 ≤ exp width := by
  have estimate := (ordinaryRationalExp_sound (argument := (6.4 : ℚ)) (scale := 7) (terms := 9)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
  norm_num [ordinaryRationalExp, sum_range_succ, Nat.factorial] at estimate
  exact (show (500 : ℝ) ≤ exp 6.4 by linarith only [estimate]).trans (exp_le_exp.mpr large)

theorem centralEarly_single_prime_prefix_linear [GeneralizedRiemannHypothesis] {x width : ℝ}
    (positive : 0 < width) (large : 500 ≤ x) (less : width ≤ log x) :
    tailDistributionPrimeCount x ≤ centralSingletonPrimeCoefficient width * x := by
  have xPositive : 0 < x := by linarith only [large]
  change (((Icc 0 ⌊x⌋₊).filter Nat.Prime).card : ℝ) ≤ _
  refine (centralOrdinary_primeCount_from500 large).trans ?_
  calc
    _ = centralOrdinaryPrimeEnvelope (log x) * x := by unfold centralOrdinaryPrimeEnvelope; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (centralOrdinary_primeEnvelope_antitone positive less) xPositive.le

set_option maxHeartbeats 1300000 in
theorem centralEarly_singleton_marked_fixed_le [GeneralizedRiemannHypothesis] {N mark : ℕ}
    (lower : 90 ≤ log (N : ℝ)) (upper : log (N : ℝ) ≤ 108) (marked : mark ∈ ordinaryPrunedLowMarkIndices N)
    (sample : ℕ → ℝ) (unit : ∀ p, 0 ≤ sample p ∧ sample p ≤ 1) :
    let length := log (N : ℝ)
    let width := centralEarlySingletonWidth length
    let P := centralSingletonPrimeCoefficient width
    (∑ r ∈ centralSingletonMarkedLast N mark sample, sprintTailTerminalChildMass (tailLastPrimeChildren r)) ≤
      (P * (P + exp (-width)) / 2 * exp ((2 / 3) * (centralEarlySingletonEffective * length))) *
        exp (-(2 / 3) * log (mark : ℝ)) := by
  dsimp only
  let length := log (N : ℝ)
  let width := centralEarlySingletonWidth length
  let P := centralSingletonPrimeCoefficient width
  let threshold := exp ((centralEarlySingletonEffective * length - log (mark : ℝ)) / 3)
  have markFacts := tail_distribution_lowMark_support marked
  have markPos : (0 : ℝ) < mark := Nat.cast_pos.mpr markFacts.1.pos
  have markLog := log_le_log markPos markFacts.2.2
  rw [log_exp] at markLog
  have widthBelow : exp width ≤ threshold := by
    unfold width threshold centralEarlySingletonWidth length
    exact exp_le_exp.mpr (by linarith only [markLog])
  have widthLower := centralEarly_single_width_bound lower
  have widthPos : 0 < width := (by norm_num : (0 : ℝ) < 6.4).trans_le widthLower
  have thresholdLarge : 500 ≤ threshold := (centralEarly_single_exp_ge500 widthLower).trans widthBelow
  have thresholdPos : 0 < threshold := exp_pos _
  have thresholdLog : width ≤ log threshold := by
    have compare := log_le_log (exp_pos _) widthBelow
    simpa only [log_exp] using compare
  have support (last : ℕ) (member : last ∈ centralSingletonMarkedLast N mark sample) :
      last.Prime ∧ (last : ℝ) ≤ threshold := by
    obtain ⟨coordinate, actual⟩ := mem_filter.mp member
    have prime := (mem_filter.mp coordinate).2.2
    have lastAbove := (mem_filter.mp coordinate).2.1
    have lastLower : 11 ≤ last := by by_contra bad; interval_cases last <;> norm_num at prime
    have lastPos : (0 : ℝ) < last := Nat.cast_pos.mpr prime.pos
    refine ⟨prime, ?_⟩
    by_cases later : 13 ≤ last
    · have cubic := (centralOrdinary_earlyPhysicalFiber_cutoffs lower upper markFacts.1.pos sample unit actual).2 later
      simp only [List.prod_nil, mul_one] at cubic
      have product := (le_div_iff₀ (pow_pos lastPos 3)).mp cubic
      have exponent : exp (log (mark : ℝ) + 3 * log (last : ℝ)) = (mark : ℝ) * (last : ℝ)^3 := by
        rw [exp_add, exp_log markPos, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
          exp_nat_mul, exp_log lastPos]
      rw [← exponent] at product
      have logBound := exp_le_exp.mp product
      exact (log_le_iff_le_exp lastPos).mp (show
        log (last : ℝ) ≤ (centralEarlySingletonEffective * length - log (mark : ℝ)) / 3 by
          unfold centralEarlySingletonEffective length
          linarith only [logBound])
    · have twelve : last ≠ 12 := by rintro rfl; norm_num at prime
      have eleven : last = 11 := by omega
      rw [eleven, Nat.cast_ofNat]
      linarith only [thresholdLarge]
  have triangle := centralSingleton_child_triangle (centralSingletonMarkedLast N mark sample) thresholdPos.le support
  have primeCount : tailDistributionPrimeCount threshold ≤ P * threshold :=
    centralEarly_single_prime_prefix_linear widthPos thresholdLarge thresholdLog
  have unitPaid : (1 : ℝ) ≤ exp (-width) * threshold := by
    rw [exp_neg, ← one_div, one_div_mul_eq_div]
    exact (one_le_div (exp_pos _)).mpr widthBelow
  have mass : 0 ≤ tailDistributionPrimeCount threshold := by unfold tailDistributionPrimeCount; positivity
  have coefNonneg : 0 ≤ P := (centralSingleton_primeCoeff_positive widthPos).le
  have linear : tailDistributionPrimeCount threshold + 1 ≤ (P + exp (-width)) * threshold := by
    rw [add_mul]
    exact add_le_add primeCount unitPaid
  change _ ≤ tailDistributionPrimeCount threshold * (tailDistributionPrimeCount threshold + 1) / 2 at triangle
  refine triangle.trans ((div_le_div_of_nonneg_right
    (mul_le_mul primeCount linear (by positivity) (mul_nonneg coefNonneg thresholdPos.le)) (by norm_num)).trans_eq ?_)
  have identity : threshold^2 = exp ((2 / 3) * (centralEarlySingletonEffective * length)) *
      exp (-(2 / 3) * log (mark : ℝ)) := by
    unfold threshold
    rw [← exp_nat_mul, ← exp_add]
    congr 1 <;> push_cast <;> ring
  calc
    _ = P * (P + exp (-width)) / 2 * threshold^2 := by ring
    _ = _ := by rw [identity]; ring

#print axioms centralEarly_singleton_marked_fixed_le

end
end UnifiedSievePilot
