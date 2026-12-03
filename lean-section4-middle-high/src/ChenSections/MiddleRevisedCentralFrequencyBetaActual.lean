import ChenSections.MiddleRevisedCentralFrequencyBeta
import SprintTailPrimeCount

namespace ChenSections.MiddleRevised

open Finset Real SectionFour UnifiedSievePilot

noncomputable section

/-- The actual R009 short-column companions retain the frozen factor below one. -/
theorem commonFrequency_actual_short_companions_full_le [GeneralizedRiemannHypothesis] {N : ℕ} {freeze : ℝ}
    (tail : 280 ≤ log (N : ℝ))
    (freezeLower : 90 ≤ freeze) (beforeLength : freeze ≤ log (N : ℝ))
    (r : ℕ) :
    4 * (∑ p ∈ commonFrequencyShortEnergyPrimes N r,
        (sqrt (exp ((1 - 2 * (31 / 96)) * log (N : ℝ))) / sqrt (p : ℝ) - 1)) ≤
      commonFrequencyShortCompanionCoefficient freeze * exp ((1 - 2 * (31 / 96)) * log (N : ℝ)) := by
  let gate := 3 / 32 * freeze - 1 / 80
  let topLog := (1 - 2 * (31 / 96)) * log (N : ℝ)
  let points := commonFrequencyShortEnergyPrimes N r
  have gatePos : 0 < gate := by dsimp [gate]; linarith
  have belowGate : (405 : ℝ) ≤ exp gate := by
    have exponential : (405 : ℝ) < exp 7 := by
      calc
        (405 : ℝ) < (2.7 : ℝ) ^ 7 := by norm_num
        _ ≤ (exp 1) ^ 7 := pow_le_pow_left₀ (by norm_num) (by linarith only [Real.exp_one_gt_d9]) 7
        _ = exp 7 := by rw [← Real.exp_nat_mul]; norm_num
    exact exponential.le.trans (exp_le_exp.mpr (by dsimp [gate]; linarith))
  have facts (p : ℕ) (member : p ∈ points) : p.Prime ∧
      3 / 32 * log (N : ℝ) - 1 / 80 ≤ log (p : ℝ) ∧ log (p : ℝ) ≤ topLog := by
    obtain ⟨shortMember, lower⟩ := Finset.mem_filter.mp member
    obtain ⟨ambient, _, upper⟩ := Finset.mem_filter.mp shortMember
    exact ⟨(Finset.mem_filter.mp ambient).2, lower, upper⟩
  have actualCutoff : (10 : ℝ) ^ (11 : ℕ) ≤ exp ((3 / 32) * log (N : ℝ) - 1 / 80) := by
    rw [← exp_log (show (0 : ℝ) < (10 : ℝ) ^ (11 : ℕ) by norm_num)]
    have logarithm : log ((10 : ℝ) ^ (11 : ℕ)) ≤ 26 :=
      sprintTailPrimeCount_logOneHundredBillion_le
    exact exp_le_exp.mpr (logarithm.trans (by linarith only [tail]))
  have topAtFreeze : (1 - 2 * (31 / 96)) * freeze ≤ log (exp topLog) := by
    rw [log_exp]
    exact mul_le_mul_of_nonneg_left beforeLength (by norm_num)
  refine commonFrequency_companion_sum_le freezeLower (exp_pos topLog) topAtFreeze points ?_ ?_
  · intro p member
    obtain ⟨prime, lower, upper⟩ := facts p member
    have pPos : (0 : ℝ) < p := Nat.cast_pos.mpr prime.pos
    have gateBefore : gate ≤ 3 / 32 * log (N : ℝ) - 1 / 80 := by dsimp [gate]; linarith only [beforeLength]
    rw [← exp_log pPos]
    exact ⟨exp_le_exp.mpr (gateBefore.trans lower), exp_le_exp.mpr upper⟩
  · intro t member
    have tLower := belowGate.trans member.1
    have tPos : 0 < t := (by norm_num : (0 : ℝ) < 405).trans_le tLower
    have logLower : gate ≤ log t := by simpa only [log_exp] using log_le_log (exp_pos gate) member.1
    have logPos : 0 < log t := gatePos.trans_le logLower
    have primeCount : (((points.filter (fun p : ℕ => (p : ℝ) ≤ t)).card : ℕ) : ℝ) ≤
        t / log t * (1 + 1.5 / log t) := by
      rcases le_or_gt ((10 : ℝ) ^ (11 : ℕ)) t with above | below
      · have inclusion : points.filter (fun p : ℕ => (p : ℝ) ≤ t) ⊆
            (Icc 0 ⌊t⌋₊).filter Nat.Prime := by
          intro p indexed
          obtain ⟨member, atMost⟩ := Finset.mem_filter.mp indexed
          exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, Nat.le_floor atMost⟩,
            (facts p member).1⟩
        exact (Nat.cast_le.mpr (Finset.card_le_card inclusion)).trans (sprintTailPrimeCount_upper above)
      · have empty : points.filter (fun p : ℕ => (p : ℝ) ≤ t) = ∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro p indexed
          obtain ⟨member, atMost⟩ := Finset.mem_filter.mp indexed
          obtain ⟨prime, start, _⟩ := facts p member
          have lower : exp ((3 / 32) * log (N : ℝ) - 1 / 80) ≤ (p : ℝ) := by
            simpa only [exp_log (Nat.cast_pos.mpr prime.pos)] using exp_le_exp.mpr start
          exact (not_le_of_gt below) (actualCutoff.trans (lower.trans atMost))
        rw [empty, Finset.card_empty, Nat.cast_zero]
        positivity
    calc
      _ ≤ t / log t * (1 + 1.5 / log t) := primeCount
      _ ≤ t / log t * (1 + 1.5 / gate) := mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1.5) gatePos logLower))
        (div_nonneg tPos.le logPos.le)
      _ = _ := by change t / log t * (1 + 1.5 / gate) = (1 + 1.5 / gate) * t / log t; ring

#print axioms commonFrequency_actual_short_companions_full_le

end

end ChenSections.MiddleRevised
