import SprintTailPrimeCountBounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

namespace UnifiedSievePilot

open Finset Real MeasureTheory ChenSections

noncomputable section

private theorem tailPrimeCount_prefix_eq (x : ℝ) :
    (((Icc 0 ⌊x⌋₊).filter Nat.Prime).card : ℝ) = (Nat.primeCounting ⌊x⌋₊ : ℝ) := by
  have support : Icc 0 ⌊x⌋₊ = range (⌊x⌋₊ + 1) := by
    ext n
    simp only [mem_Icc, mem_range, Nat.zero_le, true_and]
    omega
  rw [support]
  simp [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]

private def tailPrimeCountIntegrand (x : ℝ) : ℝ := Chebyshev.theta x / (x * log x ^ 2)

private theorem tailPrimeCount_integrable {left right : ℝ} (leftOne : 1 < left) (ordered : left ≤ right) :
    IntervalIntegrable tailPrimeCountIntegrand volume left right := by
  have continuous : ContinuousOn (fun t : ℝ => (t * log t ^ 2)⁻¹) (Set.uIcc left right) := by
    rw [Set.uIcc_of_le ordered]
    intro t member
    have aboveOne := leftOne.trans_le member.1
    have positive := zero_lt_one.trans aboveOne
    have logPositive := log_pos aboveOne
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch := positivity)
  unfold tailPrimeCountIntegrand
  simpa only [div_eq_mul_inv] using (Chebyshev.theta_mono.intervalIntegrable
    (μ := volume) (a := left) (b := right)).mul_continuousOn continuous

private theorem tailPrimeCount_primitive_derivative {x : ℝ} (oneLt : 1 < x) :
    HasDerivAt (fun t : ℝ => 1.15 * (t / log t ^ 2))
      (1.15 * (1 - 2 / log x) / log x ^ 2) x := by
  have xNonzero := (zero_lt_one.trans oneLt).ne'
  have logNonzero := (log_pos oneLt).ne'
  have derivative := (((hasDerivAt_id x).div ((hasDerivAt_log xNonzero).pow 2)
    (pow_ne_zero 2 logNonzero)).const_mul (1.15 : ℝ))
  convert derivative using 1
  · rfl
  · simp only [id_eq, Pi.pow_apply]
    field_simp [xNonzero, logNonzero]
    ring

private theorem tailPrimeCount_integralUpper [GeneralizedRiemannHypothesis] {left right : ℝ}
    (leftLower : 10^7 ≤ left) (ordered : left ≤ right) :
    (∫ t in left..right, tailPrimeCountIntegrand t) ≤
      1.15 * (right / log right ^ 2) - 1.15 * (left / log left ^ 2) := by
  have leftOne : 1 < left := (by norm_num : (1 : ℝ) < 10^7).trans_le leftLower
  have aboveOne (x : ℝ) (member : x ∈ Set.Icc left right) : 1 < x := leftOne.trans_le member.1
  have continuous : ContinuousOn (fun x : ℝ => 1.15 * (1 - 2 / log x) / log x ^ 2)
      (Set.Icc left right) := by
    intro x member
    have positive := zero_lt_one.trans (aboveOne x member)
    have logPositive := log_pos (aboveOne x member)
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch := positivity)
  have integrable := continuous.intervalIntegrable_of_Icc ordered (μ := volume)
  have estimate := intervalIntegral.integral_mono_on ordered (tailPrimeCount_integrable leftOne ordered)
    integrable (fun x member => by
      have positive := zero_lt_one.trans (aboveOne x member)
      have logPositive := log_pos (aboveOne x member)
      have actualLower := leftLower.trans member.1
      have logarithm := sprintTailPrimeCount_logTenMillion_ge.trans
        (log_le_log (by positivity : 0 < (10^7 : ℝ)) actualLower)
      have ratio : (2 : ℝ) / log x ≤ 1 / 8 :=
        (div_le_iff₀ logPositive).mpr (by linarith only [logarithm])
      have slope : 1.001 ≤ 1.15 * (1 - 2 / log x) := by linarith only [ratio]
      unfold tailPrimeCountIntegrand
      calc
        _ ≤ (1.001 * x) / (x * log x ^ 2) := div_le_div_of_nonneg_right
          (sprintTailPrimeCount_theta_coarse actualLower) (by positivity)
        _ = 1.001 / log x ^ 2 := by field_simp [positive.ne', logPositive.ne']
        _ ≤ _ := div_le_div_of_nonneg_right slope (sq_nonneg _))
  have primitive : (∫ x in left..right, 1.15 * (1 - 2 / log x) / log x ^ 2) =
      1.15 * (right / log right ^ 2) - 1.15 * (left / log left ^ 2) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ordered
    · intro x member
      exact (tailPrimeCount_primitive_derivative (aboveOne x member)).continuousAt.continuousWithinAt
    · intro x member
      exact tailPrimeCount_primitive_derivative (aboveOne x ⟨member.1.le, member.2.le⟩)
    · exact integrable
  exact estimate.trans_eq primitive

private theorem tailPrimeCount_base_integral :
    (∫ t in (2 : ℝ)..(10^7 : ℝ), tailPrimeCountIntegrand t) ≤ (10^7 : ℝ) + 1 := by
  have primeCount := Chebyshev.primeCounting_eq_theta_div_log_add_integral
    (by norm_num : (2 : ℝ) ≤ 10^7)
  change (Nat.primeCounting ⌊(10^7 : ℝ)⌋₊ : ℝ) = _ +
    ∫ t in (2 : ℝ)..(10^7 : ℝ), tailPrimeCountIntegrand t at primeCount
  have countBound : (Nat.primeCounting ⌊(10^7 : ℝ)⌋₊ : ℝ) ≤ (10^7 : ℝ) + 1 := by
    rw [← tailPrimeCount_prefix_eq]
    have support : Icc 0 ⌊(10^7 : ℝ)⌋₊ = range (⌊(10^7 : ℝ)⌋₊ + 1) := by
      ext n
      simp only [mem_Icc, mem_range, Nat.zero_le, true_and]
      omega
    rw [support]
    have natural := card_le_card (filter_subset Nat.Prime (range (⌊(10^7 : ℝ)⌋₊ + 1)))
    rw [card_range] at natural
    have converted : (↑((range (⌊(10^7 : ℝ)⌋₊ + 1)).filter Nat.Prime).card : ℝ) ≤
        (⌊(10^7 : ℝ)⌋₊ : ℝ) + 1 := by exact_mod_cast natural
    exact converted.trans (add_le_add (Nat.floor_le (by positivity)) le_rfl)
  have thetaNonnegative : 0 ≤ Chebyshev.theta (10^7 : ℝ) / log (10^7 : ℝ) :=
    div_nonneg (Chebyshev.theta_nonneg _) (log_pos (by norm_num)).le
  calc
    _ ≤ (Nat.primeCounting ⌊(10^7 : ℝ)⌋₊ : ℝ) := by
      rw [primeCount]
      exact le_add_of_nonneg_left thetaNonnegative
    _ ≤ _ := countBound

private theorem tailPrimeCount_base_absorbed {right : ℝ} (lower : 10^11 ≤ right) :
    (10^7 : ℝ) + 1 ≤ 0.1 * (right / log right ^ 2) := by
  have positive : 0 < (10^11 : ℝ) := by positivity
  have lowerLog := sprintTailPrimeCount_logTenMillion_ge.trans
    (log_le_log (by positivity : 0 < (10^7 : ℝ)) (by norm_num : (10^7 : ℝ) ≤ 10^11))
  have logarithm : 0 < log (10^11 : ℝ) := by linarith only [lowerLog]
  have square := pow_le_pow_left₀ logarithm.le sprintTailPrimeCount_logOneHundredBillion_le 2
  have endpoint : (10^11 : ℝ) / 26 ^ 2 ≤ (10^11 : ℝ) / log (10^11 : ℝ) ^ 2 :=
    div_le_div_of_nonneg_left positive.le (sq_pos_of_pos logarithm) square
  calc
    _ ≤ 0.1 * ((10^11 : ℝ) / 26 ^ 2) := by norm_num
    _ ≤ 0.1 * ((10^11 : ℝ) / log (10^11 : ℝ) ^ 2) := mul_le_mul_of_nonneg_left endpoint (by norm_num)
    _ ≤ _ := mul_le_mul_of_nonneg_left (sprintTailPrimeCount_logSquare_ratio_mono positive
      (by linarith only [lowerLog]) lower) (by norm_num)

/-- The closed real prime-count bound needed by the tail short gate. -/
theorem sprintTailPrimeCount_upper [GeneralizedRiemannHypothesis] {t : ℝ} (lower : 10^11 ≤ t) :
    (((Icc 0 ⌊t⌋₊).filter Nat.Prime).card : ℝ) ≤ t / log t * (1 + 1.5 / log t) := by
  have initialOrder : (2 : ℝ) ≤ 10^7 := by norm_num
  have finalOrder : (10^7 : ℝ) ≤ t := (by norm_num : (10^7 : ℝ) ≤ 10^11).trans lower
  have logPositive : 0 < log t := log_pos ((by norm_num : (1 : ℝ) < 10^7).trans_le finalOrder)
  have early := tailPrimeCount_integrable (by norm_num : (1 : ℝ) < 2) initialOrder
  have late := tailPrimeCount_integrable (by norm_num : (1 : ℝ) < 10^7) finalOrder
  have split := intervalIntegral.integral_add_adjacent_intervals early late
  have primeCount := Chebyshev.primeCounting_eq_theta_div_log_add_integral (initialOrder.trans finalOrder)
  change (Nat.primeCounting ⌊t⌋₊ : ℝ) = Chebyshev.theta t / log t +
    ∫ x in (2 : ℝ)..t, tailPrimeCountIntegrand x at primeCount
  rw [← split] at primeCount
  rw [tailPrimeCount_prefix_eq, primeCount]
  have terminal := div_le_div_of_nonneg_right (sprintTailPrimeCount_theta_endpoint lower) logPositive.le
  have normalizedTerminal : Chebyshev.theta t / log t ≤ t / log t + 0.005 * (t / log t ^ 2) :=
    terminal.trans_eq (by ring)
  have initial := tailPrimeCount_base_integral.trans (tailPrimeCount_base_absorbed lower)
  have later := tailPrimeCount_integralUpper (by rfl : (10^7 : ℝ) ≤ 10^7) finalOrder
  have initialScale : 0 ≤ 1.15 * ((10^7 : ℝ) / log (10^7 : ℝ) ^ 2) := by positivity
  have finalScale : 0 ≤ t / log t ^ 2 := by positivity
  rw [show t / log t * (1 + 1.5 / log t) = t / log t + 1.5 * (t / log t ^ 2) by ring]
  linarith only [normalizedTerminal, initial, later, initialScale, finalScale]

#print axioms sprintTailPrimeCount_upper

end

end UnifiedSievePilot
