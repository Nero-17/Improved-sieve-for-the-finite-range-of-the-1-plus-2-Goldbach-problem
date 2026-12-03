import SprintTailDistributionLogCount
import Mathlib.NumberTheory.AbelSummation

namespace UnifiedSievePilot

open Real Finset MeasureTheory Set
open scoped BigOperators

noncomputable section

private theorem centralOdd_inverseLog_integral {cutoff : ℝ} (height : 4 < log cutoff)
    (positive : 0 < cutoff) :
    (∫ x in sqrt cutoff..cutoff, 1 / log x ^ 2) ≤ cutoff / (log cutoff * (log cutoff - 4)) := by
  have one : 1 < cutoff := (log_pos_iff positive.le).mp (by linarith)
  have sqrtPositive : 0 < sqrt cutoff := sqrt_pos.2 positive
  have sqrtLarge : 1 < sqrt cutoff := (lt_sqrt (by norm_num)).2 (by simpa using one)
  have ordered : sqrt cutoff ≤ cutoff := (sqrt_le_left (by linarith)).2 (by nlinarith)
  have logarithm : log (sqrt cutoff) = log cutoff / 2 := log_sqrt positive.le
  have logLower (x : ℝ) (member : x ∈ Set.Icc (sqrt cutoff) cutoff) :
      log cutoff / 2 ≤ log x := by
    rw [← logarithm]
    exact log_le_log sqrtPositive member.1
  have derivative (x : ℝ) (member : x ∈ Set.Icc (sqrt cutoff) cutoff) :
      HasDerivAt (fun y : ℝ => y / log y ^ 2) ((1 - 2 / log x) / log x ^ 2) x := by
    have xPositive := sqrtPositive.trans_le member.1
    have logPositive : 0 < log x := by linarith only [height, logLower x member]
    convert (hasDerivAt_id x).div ((hasDerivAt_log xPositive.ne').pow 2)
      (pow_ne_zero _ logPositive.ne') using 1
    · rfl
    · simp only [id_eq, Nat.cast_ofNat, pow_one, Pi.pow_apply]
      field_simp <;> ring
  have integralSource : IntervalIntegrable (fun x : ℝ => 1 / log x ^ 2) volume (sqrt cutoff) cutoff := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ordered]
    intro x hx
    have xp := sqrtPositive.trans_le hx.1
    have lp : 0 < log x := by linarith only [height, logLower x hx]
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch := positivity)
  have integralTarget : IntervalIntegrable (fun x : ℝ => (1 - 2 / log x) / log x ^ 2)
      volume (sqrt cutoff) cutoff := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ordered]
    intro x hx
    have xp := sqrtPositive.trans_le hx.1
    have lp : 0 < log x := by linarith only [height, logLower x hx]
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch := positivity)
  have coefficientPositive : 0 < 1 - 4 / log cutoff := by
    exact sub_pos.mpr ((div_lt_iff₀ (show 0 < log cutoff by linarith)).2 (by linarith))
  have comparison : (1 - 4 / log cutoff) * (∫ x in sqrt cutoff..cutoff, 1 / log x ^ 2) ≤
      ∫ x in sqrt cutoff..cutoff, (1 - 2 / log x) / log x ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on ordered (integralSource.const_mul _) integralTarget
    intro x member
    have logPositive : 0 < log x := by linarith only [height, logLower x member]
    have fraction : 2 / log x ≤ 4 / log cutoff := by
      apply (div_le_div_iff₀ logPositive (show 0 < log cutoff by linarith)).2
      linarith only [logLower x member]
    rw [mul_one_div]
    exact div_le_div_of_nonneg_right (sub_le_sub_left fraction 1) (sq_nonneg _)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x member => derivative x (by rwa [uIcc_of_le ordered] at member)) integralTarget] at comparison
  have endpoint : (1 - 4 / log cutoff) * (cutoff / (log cutoff * (log cutoff - 4))) =
      cutoff / log cutoff ^ 2 := by
    field_simp [show log cutoff ≠ 0 by positivity, show log cutoff - 4 ≠ 0 by linarith]
  apply le_of_mul_le_mul_left _ coefficientPositive
  rw [endpoint]
  linarith only [comparison, show 0 ≤ sqrt cutoff / log (sqrt cutoff) ^ 2 by positivity]

/-- The odd products above the square-root split are counted by Abel summation
of their exact log weights, with no asymptotic estimate on the support. -/
theorem centralOdd_products_large_count (primes : Finset ℕ)
    {cutoff constant : ℝ} {minPairs : ℕ} (height : 4 < log cutoff)
    (positive : 0 < cutoff) (allPrime : ∀ p ∈ primes, p.Prime)
    (theta : ∀ threshold : ℝ, 0 ≤ threshold →
      (∑ p ∈ primes.filter (fun p : ℕ => (p : ℝ) ≤ threshold), log (p : ℝ)) ≤ constant * threshold) :
    (((tailOddProducts primes cutoff minPairs).filter (fun block : Finset ℕ =>
      sqrt cutoff < ∏ p ∈ block, (p : ℝ))).card : ℝ) ≤
      constant * cutoff * (∑ block ∈ tailEvenProducts primes minPairs, 1 / (∏ p ∈ block, (p : ℝ))) *
        (3 / (4 * log cutoff) + 1 / (4 * (log cutoff - 4))) := by
  classical
  let product (block : Finset ℕ) : ℕ := ∏ p ∈ block, p
  let accepted := (tailOddProducts primes cutoff minPairs).image product
  let coefficient (n : ℕ) : ℝ := if n ∈ accepted then log (n : ℝ) else 0
  let logMass (x : ℝ) : ℝ := ∑ n ∈ Finset.Icc 0 ⌊x⌋₊, coefficient n
  let residualMass := ∑ block ∈ tailEvenProducts primes minPairs, 1 / (∏ p ∈ block, (p : ℝ))
  let weight (x : ℝ) : ℝ := 1 / log x
  have one : 1 < cutoff := (log_pos_iff positive.le).mp (by linarith)
  have sqrtLarge : 1 < sqrt cutoff := (lt_sqrt (by norm_num)).2 (by simpa using one)
  have sqrtPositive : 0 < sqrt cutoff := by linarith
  have ordered : sqrt cutoff ≤ cutoff := (sqrt_le_left (by linarith)).2 (by nlinarith)
  have realProduct (block : Finset ℕ) : ((product block : ℕ) : ℝ) = ∏ p ∈ block, (p : ℝ) := by
    exact Nat.cast_prod (fun p => p) block
  have productInjective (x : ℝ) : Set.InjOn product (tailOddProducts primes x minPairs : Set (Finset ℕ)) := by
    intro left leftMem right rightMem equal
    have factors (support : Finset ℕ) (member : support ∈ tailOddProducts primes x minPairs) :
        (product support).primeFactors = support :=
      Nat.primeFactors_prod (fun p present => allPrime p ((mem_powerset.mp (mem_filter.mp member).1) present))
    rw [← factors left leftMem, ← factors right rightMem, equal]
  have prefixEq (x : ℝ) (hx : x ∈ Set.Icc (sqrt cutoff) cutoff) :
      logMass x = ∑ block ∈ tailOddProducts primes x minPairs, log (∏ p ∈ block, (p : ℝ)) := by
    have xNonnegative : 0 ≤ x := sqrtPositive.le.trans hx.1
    have matching : (Finset.Icc 0 ⌊x⌋₊).filter (fun n => n ∈ accepted) =
        (tailOddProducts primes x minPairs).image product := by
      ext n
      simp only [accepted, mem_filter, Finset.mem_Icc, zero_le, true_and, Finset.mem_image]
      constructor
      · rintro ⟨bounded, block, selected, rfl⟩
        obtain ⟨support, rank, odd, _⟩ := mem_filter.mp selected
        exact ⟨block, mem_filter.mpr ⟨support, rank, odd, by
          rw [← realProduct]; exact (Nat.le_floor_iff xNonnegative).mp bounded⟩, rfl⟩
      · rintro ⟨block, selected, rfl⟩
        obtain ⟨support, rank, odd, bounded⟩ := mem_filter.mp selected
        refine ⟨(Nat.le_floor_iff xNonnegative).mpr (by rwa [realProduct]), block, ?_, rfl⟩
        exact mem_filter.mpr ⟨support, rank, odd, bounded.trans hx.2⟩
    unfold logMass coefficient
    rw [← sum_filter, matching, sum_image (productInjective x)]
    simp only [realProduct]
  have slopeNonnegative : 0 ≤ constant := by
    have witness := theta 1 (by norm_num)
    have positiveSum : 0 ≤ ∑ p ∈ primes.filter (fun p : ℕ => (p : ℝ) ≤ 1), log (p : ℝ) := by
      exact sum_nonneg (fun p hp => log_nonneg (Nat.one_le_cast.mpr ((allPrime p (mem_filter.mp hp).1).one_le)))
    simpa using positiveSum.trans witness
  have massNonnegative : 0 ≤ residualMass := sum_nonneg (fun _ _ => by positivity)
  have prefixUpper (x : ℝ) (hx : x ∈ Set.Icc (sqrt cutoff) cutoff) :
      logMass x ≤ constant * x * residualMass := by
    rw [prefixEq x hx]
    exact tail_odd_product_log_sum_upper primes (fun p hp => (allPrime p hp).one_le)
      (sqrtPositive.le.trans hx.1) theta
  have coefficientNonnegative (n : ℕ) : 0 ≤ coefficient n := by
    by_cases active : n ∈ accepted
    · have nonzero : n ≠ 0 := by
        obtain ⟨block, selected, rfl⟩ := Finset.mem_image.mp active
        exact Finset.prod_ne_zero_iff.mpr (fun p hp =>
          (allPrime p ((mem_powerset.mp (mem_filter.mp selected).1) hp)).ne_zero)
      simp only [coefficient, active, if_true]
      exact log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr nonzero)
    · simp [coefficient, active]
  have prefixNonnegative (x : ℝ) : 0 ≤ logMass x := sum_nonneg (fun n _ => coefficientNonnegative n)
  have prefixMonotone : Monotone logMass := by
    intro x y order
    exact sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (Nat.floor_mono order))
      (fun n _ _ => coefficientNonnegative n)
  have aboveOne (x : ℝ) (member : x ∈ Set.Icc (sqrt cutoff) cutoff) : 1 < x :=
    sqrtLarge.trans_le member.1
  have derivative (x : ℝ) (member : x ∈ Set.Icc (sqrt cutoff) cutoff) :
      HasDerivAt weight (-(1 / (x * log x ^ 2))) x := by
    have xPositive := zero_lt_one.trans (aboveOne x member)
    have logarithm := log_pos (aboveOne x member)
    convert (hasDerivAt_const x (1 : ℝ)).div (hasDerivAt_log xPositive.ne') logarithm.ne' using 1
    simp only [zero_mul, one_mul, zero_sub, neg_div]
    field_simp
  have kernelContinuous : ContinuousOn (fun x : ℝ => 1 / (x * log x ^ 2))
      (Set.Icc (sqrt cutoff) cutoff) := by
    intro x hx
    have xp := zero_lt_one.trans (aboveOne x hx)
    have lp := log_pos (aboveOne x hx)
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch := positivity)
  have derivExact (x : ℝ) (member : x ∈ Set.Icc (sqrt cutoff) cutoff) :
      deriv weight x = -(1 / (x * log x ^ 2)) := (derivative x member).deriv
  have derivIntegrable : IntegrableOn (deriv weight) (Set.Icc (sqrt cutoff) cutoff) :=
    ((kernelContinuous.neg).integrableOn_Icc).congr_fun (fun x hx => (derivExact x hx).symm) measurableSet_Icc
  have matchingWindow : (Finset.Ioc ⌊sqrt cutoff⌋₊ ⌊cutoff⌋₊).filter (fun n => n ∈ accepted) =
      ((tailOddProducts primes cutoff minPairs).filter (fun block : Finset ℕ =>
        sqrt cutoff < ∏ p ∈ block, (p : ℝ))).image product := by
    ext n
    simp only [accepted, mem_filter, Finset.mem_Ioc, Finset.mem_image]
    constructor
    · rintro ⟨⟨lower, _⟩, block, selected, rfl⟩
      exact ⟨block, ⟨selected, by
        rw [← realProduct]; exact (Nat.floor_lt sqrtPositive.le).mp lower⟩, rfl⟩
    · rintro ⟨block, ⟨selected, lower⟩, rfl⟩
      exact ⟨⟨(Nat.floor_lt sqrtPositive.le).mpr (by rwa [realProduct]),
        (Nat.le_floor_iff positive.le).mpr (by rw [realProduct]; exact (mem_filter.mp selected).2.2.2)⟩,
        block, selected, rfl⟩
  have weightedWindow : (∑ n ∈ Finset.Ioc ⌊sqrt cutoff⌋₊ ⌊cutoff⌋₊, weight n * coefficient n) =
      (((tailOddProducts primes cutoff minPairs).filter (fun block : Finset ℕ =>
        sqrt cutoff < ∏ p ∈ block, (p : ℝ))).card : ℝ) := by
    calc
      _ = ∑ n ∈ (Finset.Ioc ⌊sqrt cutoff⌋₊ ⌊cutoff⌋₊).filter (fun n => n ∈ accepted), (1 : ℝ) := by
        rw [sum_filter]
        apply sum_congr rfl
        intro n member
        by_cases active : n ∈ accepted
        · have above := sqrtLarge.trans ((Nat.floor_lt sqrtPositive.le).mp (Finset.mem_Ioc.mp member).1)
          simp [weight, coefficient, active, (log_pos above).ne']
        · simp [coefficient, active]
      _ = _ := by
        rw [matchingWindow, sum_const, nsmul_eq_mul, mul_one,
          card_image_of_injOn ((productInjective cutoff).mono (filter_subset _ _))]
  have abel := sum_mul_eq_sub_sub_integral_mul coefficient (f := weight)
    sqrtPositive.le ordered (fun x hx => (derivative x hx).differentiableAt) derivIntegrable
  change _ = weight cutoff * logMass cutoff - weight (sqrt cutoff) * logMass (sqrt cutoff) -
    ∫ x in Set.Ioc (sqrt cutoff) cutoff, deriv weight x * logMass x at abel
  rw [weightedWindow, ← intervalIntegral.integral_of_le ordered] at abel
  have integralExact : (∫ x in sqrt cutoff..cutoff, deriv weight x * logMass x) =
      -(∫ x in sqrt cutoff..cutoff, (1 / (x * log x ^ 2)) * logMass x) := by
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro x member
    rw [uIcc_of_le ordered] at member
    change deriv weight x * logMass x = -(1 / (x * log x ^ 2) * logMass x)
    rw [derivExact x member, neg_mul]
  rw [integralExact] at abel
  have integralUpper :
      (∫ x in sqrt cutoff..cutoff, (1 / (x * log x ^ 2)) * logMass x) ≤
        (constant * residualMass) * (∫ x in sqrt cutoff..cutoff, 1 / log x ^ 2) := by
    rw [← intervalIntegral.integral_const_mul]
    have comparisonContinuous : ContinuousOn (fun x : ℝ => constant * residualMass * (1 / log x ^ 2))
        (Set.Icc (sqrt cutoff) cutoff) := by
      intro x hx
      have xp := zero_lt_one.trans (aboveOne x hx)
      have lp := log_pos (aboveOne x hx)
      apply ContinuousAt.continuousWithinAt
      fun_prop (disch := positivity)
    apply intervalIntegral.integral_mono_on ordered
      ((prefixMonotone.intervalIntegrable (μ := volume) (a := sqrt cutoff) (b := cutoff)).continuousOn_mul
        (uIcc_of_le ordered ▸ kernelContinuous))
      (comparisonContinuous.intervalIntegrable_of_Icc ordered)
    · intro x member
      have xp := zero_lt_one.trans (aboveOne x member)
      have lp := log_pos (aboveOne x member)
      calc
        _ ≤ (1 / (x * log x ^ 2)) * (constant * x * residualMass) :=
          mul_le_mul_of_nonneg_left (prefixUpper x member) (by positivity)
        _ = _ := by field_simp <;> ring
  have endpoint := mul_le_mul_of_nonneg_left (prefixUpper cutoff ⟨ordered, le_rfl⟩)
    (show 0 ≤ weight cutoff by unfold weight; positivity)
  have endpointNonnegative : 0 ≤ weight (sqrt cutoff) * logMass (sqrt cutoff) := by
    have lp := log_pos sqrtLarge
    exact mul_nonneg (by unfold weight; positivity) (prefixNonnegative _)
  have integralBound := mul_le_mul_of_nonneg_left (centralOdd_inverseLog_integral height positive)
    (mul_nonneg slopeNonnegative massNonnegative)
  rw [abel]
  have cost : weight cutoff * (constant * cutoff * residualMass) +
      constant * residualMass * (cutoff / (log cutoff * (log cutoff - 4))) =
      constant * cutoff * residualMass *
        (3 / (4 * log cutoff) + 1 / (4 * (log cutoff - 4))) := by
    unfold weight
    field_simp [show log cutoff ≠ 0 by positivity, show log cutoff - 4 ≠ 0 by linarith]
    <;> ring
  rw [← cost]
  linarith only [endpoint, endpointNonnegative, integralUpper, integralBound]

#print axioms centralOdd_products_large_count

end
end UnifiedSievePilot



