import SprintCentralOrdinaryLateFiniteDraw
import SprintCentralOrdinaryRankFibers
import SprintCentralOrdinaryLargeLast
import Batteries.Tactic.OpenPrivate

namespace UnifiedSievePilot

open Finset Real ChenSections
open scoped Classical BigOperators

open private centralOrdinary_lateGroup_charge_upper from SprintCentralOrdinaryLateGroup

noncomputable section

def centralOrdinaryLateRankFivePrice (length : ℝ) (prime : ℕ) : ℝ :=
  let charge := (centralLastPrimeMaxCharge prime : ℝ)
  let reciprocal := (tailLastPrimeReciprocalPrefix prime : ℝ)
  exp (-(((19 / 40) / 0.998529) * length - charge) / 2) +
    centralOrdinaryLateChargePrice length charge *
      sprintTailCoshRemainder (log ((3 / 32) * length) + 0.26282 - reciprocal)

/-- Whole physical rank-five (root) and rank-four (marked predecessors)
population at a finite last prime, on the sample's actual tested cutoff. -/
theorem centralOrdinary_late_rankFive_fiber [GeneralizedRiemannHypothesis] {N last : ℕ} {group : Fin 3}
    (lower : 108 ≤ log (N : ℝ)) (member : last ∈ centralLastPrimeGroup group)
    (sample : ℕ → ℝ) (unit : ∀ p, 0 ≤ sample p ∧ sample p ≤ 1) :
    let length := log (N : ℝ)
    let cutoff := centralOrdinaryLastDrawCutoff length last (sample last)
    ((tailDistributionUnmarkedRank N last 2 sample).card : ℝ) +
        ((tailDistributionMarkedRank N last 2 sample).card : ℝ) / 2 ≤
      cutoff * centralOrdinaryLateRankFivePrice length last := by
  intro length cutoff
  have lengthPositive : 0 < length := by dsimp only [length]; linarith only [lower]
  have cutoffLarge := centralOrdinary_late_cutoff_large lower
  have cutoffPositive : 0 < cutoff := exp_pos _
  have chargeUpper := (centralLast_group_charge_coordinates member).2.trans
    (centralOrdinary_lateGroup_charge_upper group)
  let level := ((19 / 40) / 0.998529) * length - (centralLastPrimeMaxCharge last : ℝ)
  have levelLarge : 4 < level := by dsimp only [level, length]; linarith only [lower, chargeUpper]
  have levelBound : level ≤ log cutoff := centralOrdinary_late_drawCutoff_log member (unit last)
  have tested (mark : ℕ) (eligible : mark = 1 ∨ mark ∈ ordinaryPrunedLowMarkIndices N)
      (word : List ℕ) (inFiber : word ∈ tailDistributionPreviousFiber N mark last sample) :
      ((mark * word.prod : ℕ) : ℝ) ≤ cutoff := by
    have positive : 0 < mark := by
      rcases eligible with rfl | exterior
      · decide
      · exact (tail_distribution_lowMark_support exterior).1.pos
    exact centralOrdinary_late_drawCutoff_tested lower positive sample unit inFiber
  have count := centralOrdinary_normalized_rank_fibers (minPairs := 2) sample
    cutoffLarge cutoffPositive levelLarge levelBound tested
  let predecessors := tailDistributionPredecessors length last
  have facts := centralLast_group_physical member
  have lastInside : (last : ℝ) ≤ exp ((3 / 32) * length) := by
    have bounded : (last : ℝ) ≤ 251 := by exact_mod_cast (show last ≤ 251 by omega)
    exact bounded.trans ((by norm_num : (251 : ℝ) ≤ 4500).trans cutoffLarge)
  have harmonic : (∑ p ∈ predecessors, 1 / (p : ℝ)) ≤
      log ((3 / 32) * length) + 0.26282 - (tailLastPrimeReciprocalPrefix last : ℝ) := by
    rw [centralOrdinary_predecessor_harmonic_eq length last (by omega)]
    exact centralOrdinary_latePredecessorMass lower last lastInside
  have angular := tail_even_four_angular_le predecessors harmonic
  have nonnegative : 0 ≤ 1.02 * centralOrdinaryLogCountPrice level + 1 / (2 * ((3 / 32) * length)) :=
    add_nonneg (mul_nonneg (by norm_num) (centralOrdinary_logCountPrice_nonnegative levelLarge))
      (by positivity)
  have endPrice := count.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left angular nonnegative))
  rw [mul_comm cutoff]
  exact (div_le_iff₀ cutoffPositive).mp endPrice

#print axioms centralOrdinary_late_rankFive_fiber

end
end UnifiedSievePilot
