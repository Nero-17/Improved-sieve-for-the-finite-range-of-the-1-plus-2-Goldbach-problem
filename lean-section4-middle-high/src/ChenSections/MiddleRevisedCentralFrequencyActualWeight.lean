import ChenSections.MiddleRevisedCentralFrequencyTailInterval
import ChenSections.MiddleRevisedCentralSelbergEuler
import ChenSections.SectionFour.Directed

namespace ChenSections.MiddleRevised

open Finset Real ChenSections.SectionFour.Directed

noncomputable section

private theorem commonFrequency_prime_ge_eleven {p : ℕ} (prime : p.Prime) (above : 7 < p) : 11 ≤ p := by
  by_contra! below
  interval_cases p <;> norm_num at prime

private theorem commonFrequency_local_log_le {p : ℕ} (above : 7 < p) :
    log (upperSwitchSelbergSurvival p)⁻¹ ≤ 1 / ((p : ℝ) - 2) := by
  rw [upperSwitchSelbergSurvival_inv ((by decide : 2 < 7).trans above)]
  have castAbove : (7 : ℝ) < p := by exact_mod_cast above
  have positive : 0 < (p : ℝ) - 2 := by linarith only [castAbove]
  linarith only [log_le_sub_one_of_pos (show 0 < 1 + 1 / ((p : ℝ) - 2) by positivity)]

private theorem commonFrequency_local_log_le_tau {p : ℕ} (above : 101 ≤ p) :
    log (upperSwitchSelbergSurvival p)⁻¹ ≤ commonFrequencyConductorTau * log p := by
  have castAbove : (101 : ℝ) ≤ p := by exact_mod_cast above
  have comparison : log (101 : ℝ) ≤ log p := log_le_log (by norm_num) castAbove
  have tauPos : 0 < commonFrequencyConductorTau := by unfold commonFrequencyConductorTau; positivity
  calc
    _ ≤ 1 / ((p : ℝ) - 2) := commonFrequency_local_log_le (by omega)
    _ ≤ (1 : ℝ) / 99 := one_div_le_one_div_of_le (by norm_num) (by linarith only [castAbove])
    _ = commonFrequencyConductorTau * log 101 := by
      unfold commonFrequencyConductorTau
      field_simp [(log_pos (by norm_num : (1 : ℝ) < 101)).ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left comparison tauPos.le

private theorem commonFrequency_correction_log_le_sum {N : ℕ} (positive : 0 < N) (cap : ℕ → ℝ)
    (bound : ∀ p ∈ commonFrequencySmallExcludedPrimes N,
      log (upperSwitchSelbergSurvival p)⁻¹ - commonFrequencyConductorTau * log p ≤ cap p) :
    log (upperSwitchSelbergLargeCorrection N 7) - commonFrequencyConductorTau * log (N : ℝ) ≤
      ∑ p ∈ commonFrequencySmallExcludedPrimes N, cap p := by
  let tail := N.primeFactors.filter (fun p => 7 < p)
  have tailFacts (p : ℕ) (member : p ∈ tail) : p.Prime ∧ 7 < p :=
    ⟨Nat.prime_of_mem_primeFactors (mem_filter.mp member).1, (mem_filter.mp member).2⟩
  have logSum : log (upperSwitchSelbergLargeCorrection N 7) =
      ∑ p ∈ tail, log (upperSwitchSelbergSurvival p)⁻¹ := by
    unfold upperSwitchSelbergLargeCorrection
    have filters : (N.primeFactors.filter (fun p : ℕ => 7 < p ∧ (7 : ℝ) < (p : ℝ))) = tail := by
      ext p
      simp only [tail, mem_filter]
      constructor
      · exact fun h => ⟨h.1, h.2.1⟩
      · intro h
        exact ⟨h.1, h.2, by exact_mod_cast h.2⟩
    change log (∏ p ∈ N.primeFactors.filter (fun p : ℕ => 7 < p ∧ (7 : ℝ) < (p : ℝ)),
      (upperSwitchSelbergSurvival p)⁻¹) = _
    rw [filters, log_prod (fun p member => (inv_pos.mpr (upperSwitchSelbergSurvival_pos
      ((by decide : 2 < 7).trans (tailFacts p member).2))).ne')]
  have cutoffLog : (∑ p ∈ tail, log (p : ℝ)) ≤ log (N : ℝ) := by
    have productPositive : 0 < ∏ p ∈ tail, p := prod_pos (fun p member => (tailFacts p member).1.pos)
    have productBound : (∏ p ∈ tail, p) ≤ N :=
      (prod_le_prod_of_subset_of_one_le (filter_subset _ _) (fun p member _ =>
        (Nat.prime_of_mem_primeFactors member).one_le)).trans (Nat.le_of_dvd positive (Nat.prod_primeFactors_dvd N))
    have productLog : (∑ p ∈ tail, log (p : ℝ)) = log ((∏ p ∈ tail, p : ℕ) : ℝ) := by
      push_cast
      exact (log_prod (fun p member => by exact_mod_cast (tailFacts p member).1.ne_zero)).symm
    rw [productLog]
    exact log_le_log (by exact_mod_cast productPositive) (by exact_mod_cast productBound)
  have smallEq : tail.filter (· < 101) = commonFrequencySmallExcludedPrimes N := by
    ext p
    simp only [tail, commonFrequencySmallExcludedPrimes, mem_filter]
    tauto
  have tauNonneg : 0 ≤ commonFrequencyConductorTau := by unfold commonFrequencyConductorTau; positivity
  calc
    _ ≤ log (upperSwitchSelbergLargeCorrection N 7) - commonFrequencyConductorTau * (∑ p ∈ tail, log (p : ℝ)) :=
      sub_le_sub_left (mul_le_mul_of_nonneg_left cutoffLog tauNonneg) _
    _ = ∑ p ∈ tail, (log (upperSwitchSelbergSurvival p)⁻¹ - commonFrequencyConductorTau * log p) := by
      rw [logSum, sum_sub_distrib, mul_sum]
    _ ≤ ∑ p ∈ tail, if p < 101 then cap p else 0 := by
      apply sum_le_sum
      intro p member
      by_cases small : p < 101
      · rw [ite_eq_left small]
        exact bound p (smallEq ▸ mem_filter.mpr ⟨member, small⟩)
      · rw [ite_eq_right small]
        exact sub_nonpos.mpr (commonFrequency_local_log_le_tau (le_of_not_gt small))
    _ = _ := by rw [← sum_filter, smallEq]

private theorem commonFrequency_tau_lower : (0.00218867 : ℝ) ≤ commonFrequencyConductorTau := by
  let enclosure := logRational (101 : ℚ)
  have valid : enclosure.valid = true := by decide +kernel
  have upper := (enclosure.sound valid).2.trans
    ((Rat.cast_le (K := ℝ)).mpr (show enclosure.hi ≤ (4.61513 : ℚ) by decide +kernel))
  have logUpper : log (101 : ℝ) ≤ 4.61513 := by simpa using upper
  unfold commonFrequencyConductorTau
  apply (le_div_iff₀ (show 0 < (99 : ℝ) * log 101 by positivity)).mpr
  linarith only [logUpper]

private def commonFrequencyRoundedTilt (p : ℕ) : ℤ :=
  ⌈(1000000 : ℚ) * max 0
    ((logRational (1 + 1 / ((p : ℚ) - 2))).hi - 0.00218867 * (logRational (p : ℚ)).lo)⌉

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem commonFrequency_smallTilt_checks :
    (∀ p ∈ commonFrequencySmallPrimeRange, (logRational (1 + 1 / ((p : ℚ) - 2))).valid = true ∧
      (logRational (p : ℚ)).valid = true ∧ 0 ≤ commonFrequencyRoundedTilt p) ∧
      (∑ p ∈ commonFrequencySmallPrimeRange, commonFrequencyRoundedTilt p) ≤ 503400 := by
  decide +kernel

private theorem commonFrequency_smallTilt_le {p : ℕ} (member : p ∈ commonFrequencySmallPrimeRange) :
    log (upperSwitchSelbergSurvival p)⁻¹ - commonFrequencyConductorTau * log p ≤
      (commonFrequencyRoundedTilt p : ℝ) / 1000000 := by
  obtain ⟨localValid, logValid, _⟩ := commonFrequency_smallTilt_checks.1 p member
  have pAbove := (mem_Ioo.mp (mem_filter.mp member).1).1
  have pOne : (1 : ℝ) < p := by exact_mod_cast (show 1 < p by omega)
  have localCap := ((logRational (1 + 1 / ((p : ℚ) - 2))).sound localValid).2
  rw [upperSwitchSelbergSurvival_inv (by omega)]
  push_cast at localCap
  have logLower := ((logRational (p : ℚ)).sound logValid).1
  push_cast at logLower
  have tiltLower := (mul_le_mul_of_nonneg_right commonFrequency_tau_lower (log_pos pOne).le)
  have tiltLeast := (mul_le_mul_of_nonneg_left logLower (by norm_num : (0 : ℝ) ≤ 0.00218867)).trans tiltLower
  have bounded := sub_le_sub localCap tiltLeast
  have ceilBound := Int.le_ceil ((1000000 : ℚ) * max 0
    ((logRational (1 + 1 / ((p : ℚ) - 2))).hi - 0.00218867 * (logRational (p : ℚ)).lo))
  have realBound := (Rat.cast_le (K := ℝ)).mpr ceilBound
  push_cast at realBound
  change (1000000 : ℝ) * max 0
    (((logRational (1 + 1 / ((p : ℚ) - 2))).hi : ℝ) - 0.00218867 * ((logRational (p : ℚ)).lo : ℝ)) ≤
      (commonFrequencyRoundedTilt p : ℝ) at realBound
  apply bounded.trans
  exact (le_max_right 0 _).trans ((le_div_iff₀ (by norm_num)).mpr (by linarith only [realBound]))

private theorem commonFrequency_correction_log_bound {N : ℕ} (positive : 0 < N) :
    log (upperSwitchSelbergLargeCorrection N 7) - commonFrequencyConductorTau * log (N : ℝ) ≤ 0.5034 := by
  have comparison := commonFrequency_correction_log_le_sum positive
    (fun p => (commonFrequencyRoundedTilt p : ℝ) / 1000000)
    (fun p member => commonFrequency_smallTilt_le (commonFrequency_smallExcludedPrimes_subset N member))
  have extension := Finset.sum_le_sum_of_subset_of_nonneg (commonFrequency_smallExcludedPrimes_subset N)
    (f := fun p => (commonFrequencyRoundedTilt p : ℝ) / 1000000) (fun p member _ => by
      have nonneg : (0 : ℝ) ≤ commonFrequencyRoundedTilt p := by
        exact_mod_cast (commonFrequency_smallTilt_checks.1 p member).2.2
      exact div_nonneg nonneg (by norm_num))
  refine comparison.trans (extension.trans ?_)
  rw [← Finset.sum_div, ← Int.cast_sum]
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 1000000)).mpr
  rw [show (0.5034 : ℝ) * 1000000 = 503400 by norm_num]
  exact_mod_cast commonFrequency_smallTilt_checks.2

/-- The actual conductor product over the prime divisors of `N` above seven. -/
theorem commonFrequency_actual_conductor_product_le {N : ℕ} (positive : 0 < N) :
    upperSwitchSelbergLargeCorrection N 7 ≤ 1.655 * exp (commonFrequencyConductorTau * log (N : ℝ)) := by
  let enclosure := logRational (1.655 : ℚ)
  have valid : enclosure.valid = true := by decide +kernel
  have lower := ((Rat.cast_le (K := ℝ)).mpr (show (0.5034 : ℚ) ≤ enclosure.lo by decide +kernel)).trans
    (enclosure.sound valid).1
  have logLower : (0.5034 : ℝ) ≤ log 1.655 := by simpa using lower
  rw [← exp_log (upperSwitchSelbergLargeCorrection_pos N 7), ← exp_log (by norm_num : (0 : ℝ) < 1.655), ← exp_add]
  exact exp_le_exp.mpr (by linarith only [logLower, commonFrequency_correction_log_bound positive])

/-- The actual tilt satisfies the exponential absorption bound and the endpoint error cap. -/
theorem commonFrequency_actual_tail_weight_bounds {N : ℕ} (positive : 0 < N) :
    let W := commonFrequencyTailWeight (upperSwitchSelbergLargeCorrection N 7) (log (N : ℝ))
    W ≤ exp (22 * (∑ p ∈ commonFrequencySmallExcludedPrimes N, 1 / (p : ℝ)) / 27) ∧ W ≤ 1.4 := by
  intro W
  have tiltEq : W = exp ((log (upperSwitchSelbergLargeCorrection N 7) -
      commonFrequencyConductorTau * log (N : ℝ)) * (2 / 3)) := by
    unfold W commonFrequencyTailWeight
    rw [rpow_def_of_pos (mul_pos (upperSwitchSelbergLargeCorrection_pos N 7) (exp_pos _)),
      log_mul (upperSwitchSelbergLargeCorrection_pos N 7).ne' (exp_pos _).ne', log_exp, ← sub_eq_add_neg]
  have exponentialBound := commonFrequency_correction_log_le_sum positive (fun p => (11 / 9) * (1 / (p : ℝ)))
    (fun p member => by
      have factor := (mem_filter.mp member).1
      have above := (mem_filter.mp member).2.1
      have pLower : (11 : ℝ) ≤ p := by
        exact_mod_cast (commonFrequency_prime_ge_eleven (Nat.prime_of_mem_primeFactors factor) above)
      have pPos : 0 < (p : ℝ) := by linarith only [pLower]
      have pDenom : 0 < (p : ℝ) - 2 := by linarith only [pLower]
      have tauNonneg : 0 ≤ commonFrequencyConductorTau := by unfold commonFrequencyConductorTau; positivity
      have logNonneg : 0 ≤ log (p : ℝ) := log_nonneg (by linarith only [pLower])
      calc
        _ ≤ log (upperSwitchSelbergSurvival p)⁻¹ := sub_le_self _ (mul_nonneg tauNonneg logNonneg)
        _ ≤ 1 / ((p : ℝ) - 2) := commonFrequency_local_log_le above
        _ ≤ _ := by
          rw [mul_one_div]
          exact (div_le_div_iff₀ pDenom pPos).mpr (by linarith only [pLower]))
  rw [← Finset.mul_sum] at exponentialBound
  rw [tiltEq]
  constructor
  · exact exp_le_exp.mpr (by linarith only [exponentialBound])
  · let enclosure := logRational (1.4 : ℚ)
    have valid : enclosure.valid = true := by decide +kernel
    have lower := ((Rat.cast_le (K := ℝ)).mpr (show (0.336 : ℚ) ≤ enclosure.lo by decide +kernel)).trans
      (enclosure.sound valid).1
    have logLower : (0.336 : ℝ) ≤ log 1.4 := by simpa using lower
    rw [← exp_log (by norm_num : (0 : ℝ) < 1.4)]
    exact exp_le_exp.mpr (by linarith only [logLower, commonFrequency_correction_log_bound positive])

#print axioms commonFrequency_actual_conductor_product_le
#print axioms commonFrequency_actual_tail_weight_bounds

end

end ChenSections.MiddleRevised
