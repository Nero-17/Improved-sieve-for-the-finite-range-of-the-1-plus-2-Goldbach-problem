import SprintCentralOrdinarySingletonActualAbel
import SprintCentralOrdinarySingletonActualTriangle
import SprintCentralOrdinarySingletonActualStructure
import SprintCentralOrdinarySingletonActualScalar

namespace UnifiedSievePilot

open Real Finset ChenSections MeasureTheory
open scoped Classical BigOperators

noncomputable section

set_option maxHeartbeats 1300000 in
theorem centralSingleton_marked_fixed_le [GeneralizedRiemannHypothesis] {N mark : ℕ}
    (lower : 108 ≤ log (N : ℝ)) (marked : mark ∈ ordinaryPrunedLowMarkIndices N)
    (sample : ℕ → ℝ) (unit : ∀ p, 0 ≤ sample p ∧ sample p ≤ 1) :
    let length := log (N : ℝ)
    let width := centralSingletonWidth length
    let P := centralSingletonPrimeCoefficient width
    (∑ r ∈ centralSingletonMarkedLast N mark sample, sprintTailTerminalChildMass (tailLastPrimeChildren r)) ≤
      (P * (P + exp (-width)) / 2 * exp ((2 / 3) * (centralSingletonEffective * length))) *
        exp (-(2 / 3) * log (mark : ℝ)) := by
  dsimp only
  let length := log (N : ℝ)
  let width := centralSingletonWidth length
  let P := centralSingletonPrimeCoefficient width
  let threshold := exp ((centralSingletonEffective * length - log (mark : ℝ)) / 3)
  have markFacts := tail_distribution_lowMark_support marked
  have markPos : (0 : ℝ) < mark := Nat.cast_pos.mpr markFacts.1.pos
  have markLog := log_le_log markPos markFacts.2.2
  rw [log_exp] at markLog
  have widthBelow : exp width ≤ threshold := by
    unfold width threshold centralSingletonWidth length
    exact exp_le_exp.mpr (by linarith only [markLog])
  have widthLower := (centralSingleton_width_bounds lower).1
  have widthPos : 0 < width := (by norm_num : (0 : ℝ) < 7).trans_le widthLower
  have thresholdLarge : 500 ≤ threshold := (centralSingleton_exp_ge500 widthLower).trans widthBelow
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
    · have cubic := (centralOrdinary_latePhysicalFiber_cutoffs lower markFacts.1.pos sample unit actual).2 later
      simp only [List.prod_nil, mul_one] at cubic
      have product := (le_div_iff₀ (pow_pos lastPos 3)).mp cubic
      have exponent : exp (log (mark : ℝ) + 3 * log (last : ℝ)) = (mark : ℝ) * (last : ℝ)^3 := by
        rw [exp_add, exp_log markPos, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
          exp_nat_mul, exp_log lastPos]
      rw [← exponent] at product
      have logBound := exp_le_exp.mp product
      exact (log_le_iff_le_exp lastPos).mp (show
        log (last : ℝ) ≤ (centralSingletonEffective * length - log (mark : ℝ)) / 3 by
          unfold centralSingletonEffective length
          linarith only [logBound])
    · have twelve : last ≠ 12 := by rintro rfl; norm_num at prime
      have eleven : last = 11 := by omega
      rw [eleven, Nat.cast_ofNat]
      linarith only [thresholdLarge]
  have triangle := centralSingleton_child_triangle (centralSingletonMarkedLast N mark sample) thresholdPos.le support
  have primeCount : tailDistributionPrimeCount threshold ≤ P * threshold :=
    centralSingleton_prime_prefix_linear widthPos thresholdLarge thresholdLog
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
  have identity : threshold^2 = exp ((2 / 3) * (centralSingletonEffective * length)) *
      exp (-(2 / 3) * log (mark : ℝ)) := by
    unfold threshold
    rw [← exp_nat_mul, ← exp_add]
    congr 1 <;> push_cast <;> ring
  calc
    _ = P * (P + exp (-width)) / 2 * threshold^2 := by ring
    _ = _ := by rw [identity]; ring

set_option maxHeartbeats 1400000 in
/-- The complete marked singleton price retains only the true marked
interval, with the original half coefficient. -/
theorem centralSingleton_marked_mass_le [GeneralizedRiemannHypothesis] {N : ℕ}
    (lower : 108 ≤ log (N : ℝ)) (sample : ℕ → ℝ) (unit : ∀ p, 0 ≤ sample p ∧ sample p ≤ 1) :
    let length := log (N : ℝ)
    let width := centralSingletonWidth length
    let P := centralSingletonPrimeCoefficient width
    (∑ r ∈ centralSingletonCoordinates length, (tailDistributionSingletonMarkCount N r sample : ℝ) *
      sprintTailTerminalChildMass (tailLastPrimeChildren r)) / 2 ≤
      exp (centralSingletonEffective * length - width) *
        (1.125 * P * (P + exp (-width)) * centralSingletonPrimeCoefficient ((21 / 80) * length / 2)) := by
  dsimp only
  let length := log (N : ℝ)
  let width := centralSingletonWidth length
  let P := centralSingletonPrimeCoefficient width
  let z := exp ((3 / 32) * length)
  let deadline := exp ((21 / 80) * length)
  let weight (mark : ℕ) := exp (-(2 / 3 : ℝ) * log (mark : ℝ))
  let coefficient := centralSingletonPrimeCoefficient ((3 / 32) * length)
  let front := P * (P + exp (-width)) / 2 * exp ((2 / 3) * (centralSingletonEffective * length))
  have lengthPos : 0 < length := by change 0 < log (N : ℝ); linarith only [lower]
  have zPositive : 0 < z := exp_pos _
  have zOrdered : z ≤ deadline := exp_le_exp.mpr (by linarith only [lengthPos.le])
  have logZ : (3 / 32) * length = log z := (log_exp _).symm
  have zLarge : 500 ≤ z := centralSingleton_exp_ge500 (by change 7 ≤ (3 / 32) * log (N : ℝ); linarith only [lower])
  have coefficientPositive : 0 < coefficient := centralSingleton_primeCoeff_positive (by positivity)
  have widthPositive : 0 < width := (by norm_num : (0 : ℝ) < 7).trans_le (centralSingleton_width_bounds lower).1
  have pPositive : 0 < P := centralSingleton_primeCoeff_positive widthPositive
  have frontNonnegative : 0 ≤ front := by unfold front; positivity
  have source : ordinaryPrunedLowMarkIndices N ⊆ (Ioc ⌊z⌋₊ ⌊deadline⌋₊).filter Nat.Prime := by
    intro p hp
    have support := tail_distribution_lowMark_support hp
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(Nat.floor_lt zPositive.le).mpr support.2.1,
      (Nat.le_floor_iff (exp_pos _).le).mpr support.2.2⟩, support.1⟩
  have outer : (∑ q ∈ ordinaryPrunedLowMarkIndices N, weight q) ≤
      3 * coefficient * exp ((1 / 3) * ((21 / 80) * length)) := by
    have cap := centralSingleton_outer_prime_sum zPositive zOrdered coefficientPositive.le
      (fun x hx => centralSingleton_prime_prefix_linear (by positivity : 0 < (3 / 32 : ℝ) * length)
        (zLarge.trans hx.1) (logZ.trans_le (log_le_log zPositive hx.1)))
    refine (sum_le_sum_of_subset_of_nonneg source (fun _ _ _ => (exp_pos _).le)).trans ?_
    simpa only [deadline, log_exp] using cap
  rw [centralSingleton_marked_mass_transpose]
  have individual := sum_le_sum (s := ordinaryPrunedLowMarkIndices N)
    (fun q hq => centralSingleton_marked_fixed_le lower hq sample unit)
  change (∑ q ∈ ordinaryPrunedLowMarkIndices N, ∑ r ∈ centralSingletonMarkedLast N q sample,
      sprintTailTerminalChildMass (tailLastPrimeChildren r)) ≤
    ∑ q ∈ ordinaryPrunedLowMarkIndices N, front * weight q at individual
  rw [← mul_sum] at individual
  have total := div_le_div_of_nonneg_right (individual.trans (mul_le_mul_of_nonneg_left outer frontNonnegative))
    (show (0 : ℝ) ≤ 2 by norm_num)
  have coefBound : coefficient ≤ 1.5 * centralSingletonPrimeCoefficient ((21 / 80) * length / 2) :=
    centralSingleton_primeCoeff_compare lower
  have exponent : exp ((2 / 3) * (centralSingletonEffective * length)) * exp ((1 / 3) * ((21 / 80) * length)) =
      exp (centralSingletonEffective * length - width) := by
    rw [← exp_add]
    congr 1
    unfold width centralSingletonWidth
    ring
  refine total.trans ?_
  unfold front
  calc
    _ = exp (centralSingletonEffective * length - width) * (0.75 * P * (P + exp (-width)) * coefficient) := by
      rw [← exponent]
      ring
    _ ≤ exp (centralSingletonEffective * length - width) *
        (0.75 * P * (P + exp (-width)) * (1.5 * centralSingletonPrimeCoefficient ((21 / 80) * length / 2))) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left coefBound (by positivity)) (exp_pos _).le
    _ = _ := by ring

#print axioms centralSingleton_marked_mass_le

end
end UnifiedSievePilot
