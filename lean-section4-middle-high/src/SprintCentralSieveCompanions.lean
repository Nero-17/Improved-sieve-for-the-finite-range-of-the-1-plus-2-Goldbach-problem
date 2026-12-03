import SprintCentralSievePrimeCount
import ChenSections.MiddleRevisedCentralFrequencyBeta

namespace ChenSections.MiddleRevised

open Finset Real UnifiedSievePilot

noncomputable section

/-- The actual short-column companions at any freeze used by the middle
switch, including the first freeze at ninety. -/
theorem sprintCentralSwitched_actual_short_companions_le [GeneralizedRiemannHypothesis]
    {N : ℕ} {freeze : ℝ} (freezeLower : 90 ≤ freeze)
    (beforeLength : freeze ≤ log (N : ℝ)) (r : ℕ) :
    4 * (∑ p ∈ commonFrequencyShortEnergyPrimes N r,
        (sqrt (exp ((1 - 2 * (31 / 96)) * log (N : ℝ))) / sqrt (p : ℝ) - 1)) ≤
      commonFrequencyShortCompanionCoefficient freeze * exp ((1 - 2 * (31 / 96)) * log (N : ℝ)) := by
  let gate := 3 / 32 * freeze - 1 / 80
  let topLog := (1 - 2 * (31 / 96)) * log (N : ℝ)
  let points := commonFrequencyShortEnergyPrimes N r
  have gatePos : 0 < gate := by dsimp [gate]; linarith only [freezeLower]
  have belowGate : (4000 : ℝ) ≤ exp gate := by
    rw [← exp_log (by norm_num : (0 : ℝ) < 4000)]
    apply exp_le_exp.mpr
    dsimp [gate]
    linarith only [sprintCentralPrimeCount_logAnchor.2, freezeLower]
  have facts (p : ℕ) (member : p ∈ points) : p.Prime ∧
      3 / 32 * log (N : ℝ) - 1 / 80 ≤ log (p : ℝ) ∧ log (p : ℝ) ≤ topLog := by
    obtain ⟨shortMember, lower⟩ := Finset.mem_filter.mp member
    obtain ⟨ambient, _, upper⟩ := Finset.mem_filter.mp shortMember
    exact ⟨(Finset.mem_filter.mp ambient).2, lower, upper⟩
  have topAtFreeze : (1 - 2 * (31 / 96)) * freeze ≤ log (exp topLog) := by
    rw [log_exp]
    exact mul_le_mul_of_nonneg_left beforeLength (by norm_num)
  refine commonFrequency_companion_sum_le freezeLower (exp_pos topLog) topAtFreeze points ?_ ?_
  · intro p member
    obtain ⟨prime, lower, upper⟩ := facts p member
    have pPos : (0 : ℝ) < p := Nat.cast_pos.mpr prime.pos
    have gateBefore : gate ≤ 3 / 32 * log (N : ℝ) - 1 / 80 := by
      dsimp [gate]
      linarith only [beforeLength]
    rw [← exp_log pPos]
    exact ⟨exp_le_exp.mpr (gateBefore.trans lower), exp_le_exp.mpr upper⟩
  · intro t member
    have tLower := belowGate.trans member.1
    have tPos : 0 < t := (by norm_num : (0 : ℝ) < 4000).trans_le tLower
    have logLower : gate ≤ log t := by simpa only [log_exp] using log_le_log (exp_pos gate) member.1
    have logPos : 0 < log t := gatePos.trans_le logLower
    have inclusion : points.filter (fun p : ℕ => (p : ℝ) ≤ t) ⊆
        (Icc 0 ⌊t⌋₊).filter Nat.Prime := by
      intro p indexed
      obtain ⟨member, atMost⟩ := Finset.mem_filter.mp indexed
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, Nat.le_floor atMost⟩,
        (facts p member).1⟩
    calc
      _ ≤ (((Icc 0 ⌊t⌋₊).filter Nat.Prime).card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card inclusion)
      _ ≤ t / log t * (1 + 1.5 / log t) := sprintCentralPrimeCount_upper tLower
      _ ≤ t / log t * (1 + 1.5 / gate) := mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1.5) gatePos logLower))
        (div_nonneg tPos.le logPos.le)
      _ = _ := by change t / log t * (1 + 1.5 / gate) = (1 + 1.5 / gate) * t / log t; ring

#print axioms sprintCentralSwitched_actual_short_companions_le

end

end ChenSections.MiddleRevised
