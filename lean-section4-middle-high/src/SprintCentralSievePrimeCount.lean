import SprintTailPrimeCount
import OrdinaryDirectedLog

namespace UnifiedSievePilot

open Finset Real MeasureTheory ChenSections

noncomputable section

theorem sprintCentralPrimeCount_logAnchor :
    (8.29 : ℝ) ≤ log 4000 ∧ log 4000 ≤ 8.30 := by
  have bounds := ordinaryRationalLog_sound (input := 4000) (scale := 11) (by decide) 10
  have lower := (Rat.cast_le (K := ℝ)).mpr
    (show (829 / 100 : ℚ) ≤ (ordinaryRationalLog 4000 11 10).1 by decide +kernel)
  have upper := (Rat.cast_le (K := ℝ)).mpr
    (show (ordinaryRationalLog 4000 11 10).2 ≤ (830 / 100 : ℚ) by decide +kernel)
  have result := And.intro (lower.trans bounds.1) (bounds.2.trans upper)
  norm_num at result ⊢
  exact result

private theorem centralCount_prefix_eq (x : ℝ) :
    (((Icc 0 ⌊x⌋₊).filter Nat.Prime).card : ℝ) = (Nat.primeCounting ⌊x⌋₊ : ℝ) := by
  have support : Icc 0 ⌊x⌋₊ = range (⌊x⌋₊ + 1) := by
    ext n
    simp only [mem_Icc, mem_range, Nat.zero_le, true_and]
    omega
  rw [support]
  simp [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]

private def centralCountAnchorPrimes : List ℕ :=
  2 :: PsiFinite.basePrimes.takeWhile (fun p => decide (p ≤ 4000))

private theorem centralCount_takeWhile_eq_filter (primes : List ℕ) (sorted : primes.Pairwise (· < ·)) :
    primes.takeWhile (fun p => decide (p ≤ 4000)) = primes.filter (fun p => decide (p ≤ 4000)) := by
  induction primes with
  | nil => rfl
  | cons p rest recurse =>
    obtain ⟨after, tailSorted⟩ := List.pairwise_cons.mp sorted
    by_cases before : p ≤ 4000
    · simp [before, recurse tailSorted]
    · have empty : rest.filter (fun q => decide (q ≤ 4000)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro q member
        have above : ¬q ≤ 4000 := fun bound => before ((after q member).le.trans bound)
        simp [above]
      simp [before, empty]

private theorem centralCount_anchor_as_filter :
    centralCountAnchorPrimes = 2 :: PsiFinite.basePrimes.filter (fun p => decide (p ≤ 4000)) := by
  unfold centralCountAnchorPrimes
  rw [centralCount_takeWhile_eq_filter _ PsiFinite.baseFacts.sorted]

private theorem centralCount_anchor_nodup : centralCountAnchorPrimes.Nodup := by
  rw [centralCount_anchor_as_filter]
  apply List.nodup_cons.mpr
  constructor
  · intro member
    have odd := (PsiFinite.baseFacts.prime 2 (List.mem_filter.mp member).1).2
    norm_num at odd
  · exact (PsiFinite.baseFacts.sorted.imp (fun less => ne_of_lt less)).filter _

private theorem centralCount_anchor_eq :
    centralCountAnchorPrimes.toFinset = (Icc 0 4000).filter Nat.Prime := by
  ext p
  simp only [centralCount_anchor_as_filter, List.mem_toFinset, List.mem_cons, List.mem_filter, decide_eq_true_eq,
    mem_filter, mem_Icc, Nat.zero_le, true_and]
  constructor
  · rintro (rfl | ⟨member, upper⟩)
    · exact ⟨by decide, Nat.prime_two⟩
    · exact ⟨upper, (PsiFinite.baseFacts.prime p member).1⟩
  · rintro ⟨upper, prime⟩
    rcases prime.eq_two_or_odd with two | odd
    · exact Or.inl two
    · have square : p * p ≤ PsiFinite.baseCover :=
        (Nat.mul_le_mul upper upper).trans (by decide)
      exact Or.inr ⟨PsiFinite.baseFacts.complete p prime odd square, upper⟩

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem centralCount_anchor_statistics :
    (((Icc 0 ⌊(4000 : ℝ)⌋₊).filter Nat.Prime).card : ℝ) = 550 ∧
      (3908 : ℝ) ≤ Chebyshev.theta 4000 := by
  let primes := (Icc (0 : ℕ) 4000).filter Nat.Prime
  constructor
  · have count : centralCountAnchorPrimes.length = 550 := rfl
    rw [Nat.floor_ofNat, ← centralCount_anchor_eq, List.toFinset_card_of_nodup centralCount_anchor_nodup,
      count, Nat.cast_ofNat]
  have product : (2 : ℕ) ^ 5640 ≤ ∏ p ∈ primes, p := by
    rw [show primes = centralCountAnchorPrimes.toFinset from centralCount_anchor_eq.symm,
      List.prod_toFinset _ centralCount_anchor_nodup]
    have check : (2 : ℕ) ^ 5640 ≤ centralCountAnchorPrimes.prod := by decide +kernel
    simpa using check
  have productReal : (2 : ℝ) ^ 5640 ≤ ∏ p ∈ primes, (p : ℝ) := by
    have comparison : (((2 : ℕ) ^ 5640 : ℕ) : ℝ) ≤ ((∏ p ∈ primes, p : ℕ) : ℝ) :=
      Nat.cast_le.mpr product
    simpa only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_prod] using comparison
  have logLower := (ordinaryRationalLog_sound (input := 2) (scale := 1) (by decide) 10).1
  have logTwo := ((Rat.cast_le (K := ℝ)).mpr
      (show (693 / 1000 : ℚ) ≤ (ordinaryRationalLog 2 1 10).1 by decide +kernel)).trans logLower
  have logProduct := log_le_log (by positivity : (0 : ℝ) < 2 ^ 5640) productReal
  rw [log_pow, Real.log_prod (fun p member => by
    exact_mod_cast (mem_filter.mp member).2.ne_zero)] at logProduct
  rw [Chebyshev.theta_eq_sum_Icc, Nat.floor_ofNat]
  change (3908 : ℝ) ≤ ∑ p ∈ primes, log (p : ℝ)
  norm_num at logTwo
  norm_num only [Nat.cast_ofNat] at logProduct
  linarith only [logTwo, logProduct]

private theorem centralCount_anchor_error :
    (Nat.primeCounting ⌊(4000 : ℝ)⌋₊ : ℝ) - Chebyshev.theta 4000 / log 4000 ≤
      1.39 * (4000 / log (4000 : ℝ) ^ 2) := by
  rw [← centralCount_prefix_eq, centralCount_anchor_statistics.1]
  have logarithmPositive : 0 < log (4000 : ℝ) := log_pos (by norm_num)
  have thetaRatio : (3908 : ℝ) / 8.30 ≤ Chebyshev.theta 4000 / log 4000 :=
    (div_le_div_of_nonneg_left (by norm_num) logarithmPositive sprintCentralPrimeCount_logAnchor.2).trans
      (div_le_div_of_nonneg_right centralCount_anchor_statistics.2 logarithmPositive.le)
  have mainRatio : (4000 : ℝ) / (8.30 : ℝ) ^ 2 ≤ 4000 / log (4000 : ℝ) ^ 2 :=
    div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos logarithmPositive)
      (pow_le_pow_left₀ logarithmPositive.le sprintCentralPrimeCount_logAnchor.2 _)
  linarith only [thetaRatio, mainRatio]

private theorem centralCount_theta_coarse [GeneralizedRiemannHypothesis] {x : ℝ} (lower : 4000 ≤ x) :
    Chebyshev.theta x ≤ 1.02 * x := by
  rcases le_or_gt x (10^9) with finite | analytic
  · have nonnegative : 0 ≤ x := by linarith only [lower]
    have rootLower : 40 ≤ sqrt x := (le_sqrt (by norm_num) nonnegative).mpr (by norm_num; linarith only [lower])
    have scaled := mul_le_mul_of_nonneg_right rootLower (sqrt_nonneg x)
    rw [mul_self_sqrt nonnegative] at scaled
    have psi := (abs_le.mp (PsiFinite.psi_abs_sub_le_four_fifths_sqrt_to_one_billion
      (show (1500 : ℝ) ≤ x by linarith only [lower]) finite)).2
    linarith only [scaled, psi, Chebyshev.theta_le_psi x]
  have coarse := sprintTailPrimeCount_theta_coarse ((by norm_num : (10^7 : ℝ) ≤ 10^9).trans analytic.le)
  linarith only [coarse, lower]

private theorem centralCount_log_decay {first last : ℝ} (firstLarge : 2 ≤ first) (ordered : first ≤ last) :
    last / exp (last / 2) ≤ first / exp (first / 2) := by
  have firstPositive : 0 < first := by linarith only [firstLarge]
  have difference : 0 ≤ last - first := sub_nonneg.mpr ordered
  have factor : last / first ≤ exp ((last - first) / 2) := by
    calc
      _ = 1 + (last - first) / first := by field_simp [firstPositive.ne']; ring
      _ ≤ 1 + (last - first) / 2 :=
        add_le_add le_rfl (div_le_div_of_nonneg_left difference (by norm_num) firstLarge)
      _ ≤ _ := by simpa only [add_comm] using add_one_le_exp ((last - first) / 2)
  have scaled : last ≤ first * exp ((last - first) / 2) := by
    simpa only [mul_comm] using (div_le_iff₀ firstPositive).mp factor
  calc
    _ ≤ first * exp ((last - first) / 2) / exp (last / 2) :=
      div_le_div_of_nonneg_right scaled (exp_pos _).le
    _ = _ := by
      rw [mul_div_assoc, ← exp_sub]
      have exponent : (last - first) / 2 - last / 2 = -(first / 2) := by ring
      rw [exponent, exp_neg]
      <;> simp only [div_eq_mul_inv]

private theorem centralCount_theta_endpoint [GeneralizedRiemannHypothesis] {x : ℝ}
    (lower : 4000 ≤ x) (upper : x ≤ 10^11) : Chebyshev.theta x ≤ x + 0.11 * x / log x := by
  have positive : 0 < x := by linarith only [lower]
  have logarithmPositive : 0 < log x := log_pos (by linarith only [lower])
  rcases le_or_gt x (10^9) with finite | analytic
  · have decay := centralCount_log_decay
      (show 2 ≤ log (4000 : ℝ) by linarith only [sprintCentralPrimeCount_logAnchor.1])
      (log_le_log (by norm_num : (0 : ℝ) < 4000) lower)
    have expHalf (y : ℝ) (nonnegative : 0 < y) : exp (log y / 2) = sqrt y := by
      rw [← log_sqrt nonnegative.le, exp_log (sqrt_pos.mpr nonnegative)]
    rw [expHalf x positive, expHalf 4000 (by norm_num)] at decay
    have rootLower : (63 : ℝ) ≤ sqrt 4000 := (le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
    have fraction : log x / sqrt x ≤ 8.30 / 63 :=
      decay.trans ((div_le_div_of_nonneg_right sprintCentralPrimeCount_logAnchor.2 (sqrt_nonneg _)).trans
        (div_le_div_of_nonneg_left (by norm_num) (by norm_num) rootLower))
    have logScaled : (4 / 5 : ℝ) * log x ≤ 0.11 * sqrt x := by
      have crossed := (div_le_iff₀ (sqrt_pos.mpr positive)).mp fraction
      linarith only [crossed, sqrt_nonneg x]
    have multiplied := mul_le_mul_of_nonneg_right logScaled (sqrt_nonneg x)
    rw [mul_assoc (0.11 : ℝ) (sqrt x) (sqrt x), mul_self_sqrt positive.le] at multiplied
    have error : (4 / 5 : ℝ) * sqrt x ≤ 0.11 * x / log x :=
      (le_div_iff₀ logarithmPositive).mpr (by nlinarith only [multiplied])
    have psi := (abs_le.mp (PsiFinite.psi_abs_sub_le_four_fifths_sqrt_to_one_billion
      (show (1500 : ℝ) ≤ x by linarith only [lower]) finite)).2
    linarith only [error, psi, Chebyshev.theta_le_psi x]
  have coarse := sprintTailPrimeCount_theta_coarse ((by norm_num : (10^7 : ℝ) ≤ 10^9).trans analytic.le)
  have logarithm := (log_le_log positive upper).trans sprintTailPrimeCount_logOneHundredBillion_le
  have error : 0.001 * x ≤ 0.11 * x / log x := by
    apply (le_div_iff₀ logarithmPositive).mpr
    nlinarith only [mul_le_mul_of_nonneg_left logarithm positive.le, positive]
  linarith only [coarse, error]

private def centralCountIntegrand (t : ℝ) : ℝ := Chebyshev.theta t / (t * log t ^ 2)

private theorem centralCount_integrable {left right : ℝ} (leftOne : 1 < left) (ordered : left ≤ right) :
    IntervalIntegrable centralCountIntegrand volume left right := by
  have continuous : ContinuousOn (fun t : ℝ => (t * log t ^ 2)⁻¹) (Set.uIcc left right) := by
    rw [Set.uIcc_of_le ordered]
    intro t member
    have aboveOne := leftOne.trans_le member.1
    have positive := zero_lt_one.trans aboveOne
    have logPositive := log_pos aboveOne
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch := positivity)
  unfold centralCountIntegrand
  simpa only [div_eq_mul_inv] using (Chebyshev.theta_mono.intervalIntegrable
    (μ := volume) (a := left) (b := right)).mul_continuousOn continuous

private theorem centralCount_primitive {t : ℝ} (aboveOne : 1 < t) :
    HasDerivAt (fun x : ℝ => 1.39 * (x / log x ^ 2))
      (1.39 * (1 - 2 / log t) / log t ^ 2) t := by
  have xNonzero := (zero_lt_one.trans aboveOne).ne'
  have logarithmNonzero := (log_pos aboveOne).ne'
  have derivative := (((hasDerivAt_id t).div ((hasDerivAt_log xNonzero).pow 2)
    (pow_ne_zero 2 logarithmNonzero)).const_mul (1.39 : ℝ))
  convert derivative using 1
  · rfl
  · simp only [id_eq, Pi.pow_apply]
    field_simp [xNonzero, logarithmNonzero]
    ring

private theorem centralCount_integral_upper [GeneralizedRiemannHypothesis] {right : ℝ} (lower : 4000 ≤ right) :
    (∫ t in (4000 : ℝ)..right, centralCountIntegrand t) ≤
      1.39 * (right / log right ^ 2) - 1.39 * (4000 / log (4000 : ℝ) ^ 2) := by
  have aboveOne (x : ℝ) (member : x ∈ Set.Icc (4000 : ℝ) right) : 1 < x :=
    (by norm_num : (1 : ℝ) < 4000).trans_le member.1
  have continuous : ContinuousOn (fun x : ℝ => 1.39 * (1 - 2 / log x) / log x ^ 2)
      (Set.Icc (4000 : ℝ) right) := by
    intro x member
    have positive := zero_lt_one.trans (aboveOne x member)
    have logPositive := log_pos (aboveOne x member)
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch := positivity)
  have integrable := continuous.intervalIntegrable_of_Icc lower (μ := volume)
  have estimate := intervalIntegral.integral_mono_on lower (centralCount_integrable (by norm_num) lower)
    integrable (fun x member => by
      have positive := zero_lt_one.trans (aboveOne x member)
      have logPositive := log_pos (aboveOne x member)
      have logarithm := sprintCentralPrimeCount_logAnchor.1.trans (log_le_log (by norm_num) member.1)
      have ratio : (2 : ℝ) / log x ≤ 1 / 4 := (div_le_iff₀ logPositive).mpr (by linarith only [logarithm])
      have slope : (1.02 : ℝ) ≤ 1.39 * (1 - 2 / log x) := by linarith only [ratio]
      unfold centralCountIntegrand
      calc
        _ ≤ (1.02 * x) / (x * log x ^ 2) :=
          div_le_div_of_nonneg_right (centralCount_theta_coarse member.1) (by positivity)
        _ = 1.02 / log x ^ 2 := by field_simp [positive.ne', logPositive.ne']
        _ ≤ _ := div_le_div_of_nonneg_right slope (sq_nonneg _))
  have primitive : (∫ x in (4000 : ℝ)..right, 1.39 * (1 - 2 / log x) / log x ^ 2) =
      1.39 * (right / log right ^ 2) - 1.39 * (4000 / log (4000 : ℝ) ^ 2) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le lower
    · intro x member
      exact (centralCount_primitive (aboveOne x member)).continuousAt.continuousWithinAt
    · intro x member
      exact centralCount_primitive (aboveOne x ⟨member.1.le, member.2.le⟩)
    · exact integrable
  exact estimate.trans_eq primitive

/-- A closed real prime count cap on every short-frequency prefix in the
middle range, using a small exact anchor and the verified finite and analytic theta bounds. -/
theorem sprintCentralPrimeCount_upper [GeneralizedRiemannHypothesis] {t : ℝ} (lower : 4000 ≤ t) :
    (((Icc 0 ⌊t⌋₊).filter Nat.Prime).card : ℝ) ≤ t / log t * (1 + 1.5 / log t) := by
  rcases le_or_gt t (10^11) with finite | analytic
  · have logPositive : 0 < log t := log_pos (by linarith only [lower])
    have early := centralCount_integrable (by norm_num : (1 : ℝ) < 2) (by norm_num : (2 : ℝ) ≤ 4000)
    have late := centralCount_integrable (by norm_num : (1 : ℝ) < 4000) lower
    have split := intervalIntegral.integral_add_adjacent_intervals early late
    have anchor := Chebyshev.primeCounting_eq_theta_div_log_add_integral (by norm_num : (2 : ℝ) ≤ 4000)
    change (Nat.primeCounting ⌊(4000 : ℝ)⌋₊ : ℝ) =
      Chebyshev.theta 4000 / log 4000 + ∫ x in (2 : ℝ)..4000, centralCountIntegrand x at anchor
    have count := Chebyshev.primeCounting_eq_theta_div_log_add_integral (by linarith only [lower] : (2 : ℝ) ≤ t)
    change (Nat.primeCounting ⌊t⌋₊ : ℝ) =
      Chebyshev.theta t / log t + ∫ x in (2 : ℝ)..t, centralCountIntegrand x at count
    rw [← split] at count
    have terminal := div_le_div_of_nonneg_right (centralCount_theta_endpoint lower finite) logPositive.le
    have normalizedTerminal : Chebyshev.theta t / log t ≤ t / log t + 0.11 * (t / log t ^ 2) :=
      terminal.trans_eq (by ring)
    rw [centralCount_prefix_eq, count,
      show t / log t * (1 + 1.5 / log t) = t / log t + 1.5 * (t / log t ^ 2) by ring]
    linarith only [anchor, centralCount_anchor_error, centralCount_integral_upper lower, normalizedTerminal]
  · exact sprintTailPrimeCount_upper analytic.le

#print axioms sprintCentralPrimeCount_upper

end

end UnifiedSievePilot
