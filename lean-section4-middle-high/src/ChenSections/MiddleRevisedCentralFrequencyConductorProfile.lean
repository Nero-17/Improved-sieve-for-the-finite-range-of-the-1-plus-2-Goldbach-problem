import ChenSections.MiddleRevisedCentralFrequencyLowTriples
import ChenSections.Section4SpectralPowerIntegral

namespace ChenSections.MiddleRevised

open Finset Real

noncomputable section

private def commonFrequencySecondMomentHead : Finset ℕ := (Icc 1 2000).filter (fun n => n.Coprime 210)

private def commonFrequencySecondMomentNumerator (n : ℕ) : ℕ := (100000000 + n ^ 2 - 1) / n ^ 2

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem commonFrequency_secondMoment_certificate :
    (∀ n ∈ commonFrequencySecondMomentHead,
      100000000 ≤ commonFrequencySecondMomentNumerator n * n ^ 2) ∧
    (∑ n ∈ commonFrequencySecondMomentHead, commonFrequencySecondMomentNumerator n) ≤ 103120000 := by
  decide +kernel

/-- Finite subsets of the units modulo 210 have the required second reciprocal moment. -/
theorem commonFrequency_coprime_reciprocal_square_sum_le (points : Finset ℕ)
    (coprime : ∀ n ∈ points, n.Coprime 210) : (∑ n ∈ points, 1 / (n : ℝ) ^ 2) ≤ 1.032 := by
  let weight (n : ℕ) := 1 / (n : ℝ) ^ 2
  have head : (∑ n ∈ commonFrequencySecondMomentHead, weight n) ≤ 1.0312 := by
    calc
      _ ≤ ∑ n ∈ commonFrequencySecondMomentHead, (commonFrequencySecondMomentNumerator n : ℝ) / 100000000 := by
        apply Finset.sum_le_sum
        intro n member
        have positive : (0 : ℝ) < n := Nat.cast_pos.mpr (mem_Icc.mp (mem_filter.mp member).1).1
        have computed := (Nat.cast_le (α := ℝ)).mpr (commonFrequency_secondMoment_certificate.1 n member)
        push_cast at computed
        exact (div_le_div_iff₀ (sq_pos_of_pos positive) (by norm_num)).mpr (by simpa using computed)
      _ ≤ _ := by
        rw [← Finset.sum_div, ← Nat.cast_sum]
        apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 100000000)).mpr
        rw [show (1.0312 : ℝ) * 100000000 = 103120000 by norm_num]
        exact_mod_cast commonFrequency_secondMoment_certificate.2
  have prefixSubset : points.filter (· ≤ 2000) ⊆ commonFrequencySecondMomentHead := by
    intro n member
    obtain ⟨inPoints, below⟩ := mem_filter.mp member
    have positive : 0 < n := by
      by_contra! zero
      have : n = 0 := by omega
      simpa [this] using coprime n inPoints
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨positive, below⟩, coprime n inPoints⟩
  have prefixMass := (Finset.sum_le_sum_of_subset_of_nonneg (f := weight) prefixSubset (fun _ _ _ => by unfold weight; positivity)).trans head
  have inverseRpow {x : ℝ} (nonneg : 0 ≤ x) : x ^ (-(2 : ℝ)) = 1 / x ^ 2 := by
    rw [rpow_neg nonneg, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, one_div]
  have tail := Section4Spectrum.power_tail_at 2 2000 (by norm_num) (by norm_num)
    (points.filter (fun n => ¬ n ≤ 2000)) (fun n member => by
      exact_mod_cast (le_of_lt (lt_of_not_ge (mem_filter.mp member).2) : (2000 : ℕ) ≤ n))
  have tailMass : (∑ n ∈ points.filter (fun n => ¬ n ≤ 2000), weight n) ≤ 0.000501 := by
    simp_rw [inverseRpow (Nat.cast_nonneg _)] at tail
    change (∑ n ∈ points.filter (fun n => ¬ n ≤ 2000), weight n) ≤ _ at tail
    refine tail.trans ?_
    rw [inverseRpow (by norm_num), show (1 - (2 : ℝ)) = -(1 : ℝ) by norm_num, Real.rpow_neg (by norm_num), Real.rpow_one]
    norm_num
  change (∑ n ∈ points, weight n) ≤ _
  rw [← Finset.sum_filter_add_sum_filter_not points (· ≤ 2000) weight]
  linarith only [prefixMass, tailMass]

def commonFrequencyMinimumConductor (length : ℝ) : ℝ :=
  commonFrequencyCut length / sqrt (105 * upperSwitchSelbergLevel length)

def commonFrequencyConductorLogWidth (length : ℝ) : ℝ :=
  log (upperSwitchSelbergLevel length / commonFrequencyMinimumConductor length)

theorem commonFrequency_minimumConductor_gt {length : ℝ} (lengthLower : 90 ≤ length) :
    9000 < commonFrequencyMinimumConductor length := by
  unfold commonFrequencyMinimumConductor
  exact (lt_div_iff₀ (sqrt_pos.mpr (mul_pos (by norm_num) (exp_pos _)))).mpr
    (commonFrequency_cut_gt_nine_thousand_sqrt_level lengthLower)

theorem commonFrequency_minimum_le_conductor_cut (length : ℝ) {modulus : ℝ} (modulusPos : 0 < modulus)
    (modulusBound : modulus ≤ 105 * upperSwitchSelbergLevel length) :
    commonFrequencyMinimumConductor length ≤ commonFrequencyCut length / sqrt modulus := by
  unfold commonFrequencyMinimumConductor
  exact div_le_div_of_nonneg_left (by unfold commonFrequencyCut; positivity) (sqrt_pos.mpr modulusPos)
    (sqrt_le_sqrt modulusBound)

theorem commonFrequency_conductorLogWidth_nonneg {length : ℝ} (lengthLower : 90 ≤ length) :
    0 ≤ commonFrequencyConductorLogWidth length := by
  have cutPos : 0 < commonFrequencyCut length := by unfold commonFrequencyCut; positivity
  have levelPos : 0 < upperSwitchSelbergLevel length := exp_pos _
  have headPos : 0 < 105 * upperSwitchSelbergLevel length := mul_pos (by norm_num) levelPos
  have minPos : 0 < commonFrequencyMinimumConductor length := div_pos cutPos (sqrt_pos.mpr headPos)
  have logLevel : log (upperSwitchSelbergLevel length) = 19 / 80 * length - 4 := by
    unfold upperSwitchSelbergLevel
    rw [log_exp]
  have logCut : log (commonFrequencyCut length) = log (4 / 5) + (1 - 3 / 32) / 4 * length := by
    unfold commonFrequencyCut
    rw [log_mul (by norm_num) (exp_pos _).ne', log_exp]
  unfold commonFrequencyConductorLogWidth
  rw [log_div levelPos.ne' minPos.ne', commonFrequencyMinimumConductor,
    log_div cutPos.ne' (sqrt_pos.mpr headPos).ne', log_sqrt headPos.le,
    log_mul (by norm_num) levelPos.ne', logLevel, logCut]
  linarith only [lengthLower, log_nonpos (by norm_num : (0 : ℝ) ≤ 4 / 5) (by norm_num : (4 / 5 : ℝ) ≤ 1),
    log_nonneg (by norm_num : (1 : ℝ) ≤ 105)]

/-- The endpoint error of every nonempty group is at most its available length. -/
theorem commonFrequency_harmonicEndpointRatio_le_one {length : ℝ} (lengthLower : 90 ≤ length) (lengthUpper : length ≤ 108) :
    0.237 + 1100 * commonFrequencyHarmonicUpper (upperSwitchSelbergLevel length) /
      commonFrequencyMinimumConductor length ≤ 1 := by
  have levelLog : log (upperSwitchSelbergLevel length) = 19 / 80 * length - 4 := by
    unfold upperSwitchSelbergLevel
    rw [log_exp]
  have levelLarge : (100 : ℝ) ≤ upperSwitchSelbergLevel length := by
    calc
      _ ≤ (2.7 : ℝ) ^ 5 := by norm_num
      _ ≤ (exp 1) ^ 5 := pow_le_pow_left₀ (by norm_num) (by linarith only [exp_one_gt_d9]) 5
      _ = exp 5 := by rw [← exp_nat_mul]; norm_num
      _ ≤ _ := exp_le_exp.mpr (by linarith)
  have error : 106 / (35 * upperSwitchSelbergLevel length) ≤ (0.031 : ℝ) := by
    apply (div_le_iff₀ (show 0 < (35 : ℝ) * upperSwitchSelbergLevel length by
      exact mul_pos (by norm_num) (exp_pos _))).mpr
    linarith only [levelLarge]
  have harmonic : commonFrequencyHarmonicUpper (upperSwitchSelbergLevel length) ≤ 6 := by
    unfold commonFrequencyHarmonicUpper
    rw [levelLog]
    linarith only [lengthUpper, error]
  have least := commonFrequency_minimumConductor_gt lengthLower
  have fraction : 1100 * commonFrequencyHarmonicUpper (upperSwitchSelbergLevel length) /
      commonFrequencyMinimumConductor length ≤ 6600 / 9000 := by
    apply (div_le_iff₀ (show 0 < commonFrequencyMinimumConductor length by linarith only [least])).mpr
    linarith only [harmonic, least]
  linarith only [fraction]

#print axioms commonFrequency_coprime_reciprocal_square_sum_le
#print axioms commonFrequency_harmonicEndpointRatio_le_one

end

end ChenSections.MiddleRevised
