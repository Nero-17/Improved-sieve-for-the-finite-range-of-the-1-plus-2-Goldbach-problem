import ChenSections.MiddleRevisedCentralFrequencyHighSupport
import ChenSections.MiddleRevisedCentralFrequencyOuterHarmonic
import ChenSections.MiddleRevisedCentralFrequencyHighDecay

namespace ChenSections.MiddleRevised

open Finset Real
open scoped Classical

noncomputable section

theorem commonFrequency_highU_reciprocal_le {N head r j v : ℕ} (NPos : 0 < N)
    (lengthLower : 90 ≤ log (N : ℝ)) (headDvd : head ∣ 105)
    (rMem : r ∈ upperSwitchSelbergIndices N (upperSwitchSelbergLevel (log (N : ℝ))))
    (jMem : j ∈ commonFrequencyHighColumns N (log (N : ℝ)))
    (vMem : v ∈ commonFrequencyHighVSet N (log (N : ℝ)) head r j) :
    let length := log (N : ℝ)
    let R := upperSwitchSelbergLevel length
    let W := commonFrequencyTailWeight (upperSwitchSelbergLargeCorrection N 7) length
    W * (∑ u ∈ commonFrequencyHighUSet N length head r j v, commonFrequencySelbergC u / (u : ℝ)) ≤
      0.237 * commonFrequencyConductorLogWidth length +
        1100 * commonFrequencyHarmonicUpper R / commonFrequencyMinimumConductor length := by
  intro length R W
  let lower := commonFrequencyGroupCut length head j v
  let upper := commonFrequencyGroupWidth R r j
  let minimum := commonFrequencyMinimumConductor length
  have RPos : 0 < R := exp_pos _
  have minimumPos : 0 < minimum := (by norm_num : (0 : ℝ) < 9000).trans (commonFrequency_minimumConductor_gt lengthLower)
  obtain ⟨_, _, lowerMinimum, ordered⟩ := commonFrequency_highV_bounds headDvd rMem jMem vMem
  have lowerPos : 0 < lower := minimumPos.trans_le lowerMinimum
  have upperR : upper ≤ R := (commonFrequency_groupWidth_bounds rMem jMem).2
  have logLe : log (upper / lower) ≤ commonFrequencyConductorLogWidth length :=
    log_le_log (div_pos (lowerPos.trans ordered) lowerPos)
      ((div_le_div_of_nonneg_right upperR lowerPos.le).trans (div_le_div_of_nonneg_left RPos.le minimumPos lowerMinimum))
  have harmonicNonneg : 0 ≤ commonFrequencyHarmonicUpper R :=
    (commonFrequency_coprimeHarmonic_nonneg N R).trans
      ((commonFrequency_coprimeHarmonic_le_unrestricted N R).trans (commonFrequency_coprimeHarmonic_le RPos))
  have reciprocal := commonFrequency_weighted_tail_reciprocal_le NPos lowerPos ordered.le RPos
    (commonFrequencyHighUSet N length head r j v) (fun u uMem => by
      obtain ⟨indexed, above, below, _⟩ := mem_filter.mp uMem
      exact ⟨indexed, above, below⟩)
  exact reciprocal.trans (add_le_add (mul_le_mul_of_nonneg_left logLe (by norm_num))
    (div_le_div_of_nonneg_left (by positivity) minimumPos lowerMinimum))

/-- The three R009 high conductor sums for one head modulus, with their actual coefficients and cuts. -/
theorem commonFrequency_actual_high_conductor_totals_full {N head : ℕ} (lengthLower : 90 ≤ log (N : ℝ))
    (headDvd : head ∣ 105) {shortTop beta : ℝ}
    (shortTopNonneg : 0 ≤ shortTop) (betaNonneg : 0 ≤ beta) :
    let length := log (N : ℝ)
    let R := upperSwitchSelbergLevel length
    let harmonic := commonFrequencyHarmonicUpper R
    let W := commonFrequencyTailWeight (upperSwitchSelbergLargeCorrection N 7) length
    let rows := upperSwitchSelbergIndices N R
    let columns := commonFrequencyHighColumns N length
    let vSet := commonFrequencyHighVSet N length head
    let uSet := commonFrequencyHighUSet N length head
    (∑ r ∈ rows, upperSwitchSelbergWeight r *
      ∑ j ∈ columns, ∑ v ∈ vSet r j, commonFrequencySelbergC v * commonFrequencyGroupWidth R r j) ≤
        (R ^ 2 / W) * commonFrequencyConductorA R harmonic ∧
    (∑ r ∈ rows, upperSwitchSelbergWeight r *
      ∑ j ∈ columns, ∑ v ∈ vSet r j, commonFrequencySelbergC v * ∑ u ∈ uSet r j v, commonFrequencySelbergC u) ≤
        (R ^ 2 / W ^ 2) * commonFrequencyConductorB R harmonic ∧
    (∑ r ∈ rows, upperSwitchSelbergWeight r * ∑ j ∈ columns, ∑ v ∈ vSet r j,
      commonFrequencySelbergC v * ∑ u ∈ uSet r j v,
        commonFrequencySelbergC u * (shortTop * beta / (2 * ((head : ℝ) * j * v * u)))) ≤
          (R ^ 2 / W ^ 2) * commonFrequencyConductorLength R harmonic shortTop beta
            (commonFrequencyConductorLogWidth length) (commonFrequencyMinimumConductor length) / (head : ℝ) := by
  intro length R harmonic W rows columns vSet uSet
  have NPos : 0 < N := by
    by_contra! nonpositive
    have zero : N = 0 := by omega
    norm_num [zero] at lengthLower
  have headPos := Nat.pos_of_dvd_of_pos headDvd (by decide : 0 < (105 : ℕ))
  have RPos : 0 < R := exp_pos _
  have logLower : 17.375 ≤ log R := by
    dsimp only [R, upperSwitchSelbergLevel]
    rw [log_exp]
    change 90 ≤ length at lengthLower
    linarith only [lengthLower]
  have WPos : 0 < W := commonFrequency_tail_weight_pos (upperSwitchSelbergLargeCorrection_pos N 7)
  have harmonicBound := (commonFrequency_coprimeHarmonic_le_unrestricted N R).trans (commonFrequency_coprimeHarmonic_le RPos)
  have harmonicNonneg : 0 ≤ harmonic := (commonFrequency_coprimeHarmonic_nonneg N R).trans harmonicBound
  have minimumPos : 0 < commonFrequencyMinimumConductor length :=
    (by norm_num : (0 : ℝ) < 9000).trans (commonFrequency_minimumConductor_gt lengthLower)
  have rowMoments := commonFrequency_selbergWeight_reciprocal_bounds N R
  have columnSecond := commonFrequency_coprime_reciprocal_square_sum_le columns
    (fun j member => (mem_commonFrequencyCoprimePrefix.mp (mem_filter.mp member).1).2.2)
  have widthMoments := commonFrequency_width_totals rows columns upperSwitchSelbergWeight RPos harmonicNonneg
    rowMoments.1 harmonicBound rowMoments.2 columnSecond
  have vBound (r : ℕ) (rMem : r ∈ rows) (j : ℕ) (jMem : j ∈ columns) :
      W * (∑ v ∈ vSet r j, commonFrequencySelbergC v) ≤ 0.237 * commonFrequencyGroupWidth R r j + 1100 * harmonic :=
    commonFrequency_high_weighted_prefix_le_actual NPos RPos (commonFrequency_groupWidth_bounds rMem jMem).1.le
      (vSet r j) (fun v member => ⟨(mem_filter.mp member).1, (mem_filter.mp member).2.1⟩)
  have vLinear (r : ℕ) (rMem : r ∈ rows) (j : ℕ) (jMem : j ∈ columns) :
      W * (∑ v ∈ vSet r j, commonFrequencySelbergC v) ≤ commonFrequencyGroupWidth R r j :=
    commonFrequency_active_v_mass_le (vSet r j) commonFrequencySelbergC RPos.le minimumPos (vBound r rMem j jMem)
      (fun ⟨v, member⟩ => let support := commonFrequency_highV_bounds headDvd rMem jMem member
        support.2.2.1.trans support.2.2.2.le)
      (commonFrequency_harmonicEndpointRatio_full_le_one lengthLower)
  have uBound (r : ℕ) (rMem : r ∈ rows) (j : ℕ) (jMem : j ∈ columns) (v : ℕ) (_ : v ∈ vSet r j) :
      W * (∑ u ∈ uSet r j v, commonFrequencySelbergC u) ≤ 0.237 * commonFrequencyGroupWidth R r j + 1100 * harmonic :=
    commonFrequency_high_weighted_prefix_le_actual NPos RPos (commonFrequency_groupWidth_bounds rMem jMem).1.le
      (uSet r j v) (fun u member => ⟨(mem_filter.mp member).1, (mem_filter.mp member).2.2.1⟩)
  have constants := commonFrequency_conductor_constant_totals rows columns vSet uSet upperSwitchSelbergWeight
    commonFrequencySelbergC RPos harmonicNonneg WPos (fun r _ => upperSwitchSelbergWeight_nonneg r)
    commonFrequency_selbergC_nonneg widthMoments.1 widthMoments.2 vBound vLinear uBound
  have lengthCondition := commonFrequency_high_outer_harmonic_le NPos RPos logLower vSet
    (fun r _ j _ => Finset.filter_subset _ _)
  have lengthTotal := commonFrequency_conductor_length_total rows columns vSet uSet upperSwitchSelbergWeight
    commonFrequencySelbergC head RPos WPos headPos harmonicNonneg shortTopNonneg betaNonneg
    (commonFrequency_conductorLogWidth_nonneg lengthLower) minimumPos
    (fun r _ => upperSwitchSelbergWeight_nonneg r) commonFrequency_selbergC_nonneg
    (fun _ rMem _ jMem _ vMem => commonFrequency_highU_reciprocal_le NPos lengthLower headDvd rMem jMem vMem)
    lengthCondition
  exact ⟨constants.1, constants.2, lengthTotal⟩

set_option linter.unusedVariables false in
theorem commonFrequency_actual_high_conductor_totals {N head : ℕ} (lengthLower : 90 ≤ log (N : ℝ))
    (lengthUpper : log (N : ℝ) ≤ 108) (headDvd : head ∣ 105) {shortTop beta : ℝ}
    (shortTopNonneg : 0 ≤ shortTop) (betaNonneg : 0 ≤ beta) :
    let length := log (N : ℝ)
    let R := upperSwitchSelbergLevel length
    let harmonic := commonFrequencyHarmonicUpper R
    let W := commonFrequencyTailWeight (upperSwitchSelbergLargeCorrection N 7) length
    let rows := upperSwitchSelbergIndices N R
    let columns := commonFrequencyHighColumns N length
    let vSet := commonFrequencyHighVSet N length head
    let uSet := commonFrequencyHighUSet N length head
    (∑ r ∈ rows, upperSwitchSelbergWeight r *
      ∑ j ∈ columns, ∑ v ∈ vSet r j, commonFrequencySelbergC v * commonFrequencyGroupWidth R r j) ≤
        (R ^ 2 / W) * commonFrequencyConductorA R harmonic ∧
    (∑ r ∈ rows, upperSwitchSelbergWeight r *
      ∑ j ∈ columns, ∑ v ∈ vSet r j, commonFrequencySelbergC v * ∑ u ∈ uSet r j v, commonFrequencySelbergC u) ≤
        (R ^ 2 / W ^ 2) * commonFrequencyConductorB R harmonic ∧
    (∑ r ∈ rows, upperSwitchSelbergWeight r * ∑ j ∈ columns, ∑ v ∈ vSet r j,
      commonFrequencySelbergC v * ∑ u ∈ uSet r j v,
        commonFrequencySelbergC u * (shortTop * beta / (2 * ((head : ℝ) * j * v * u)))) ≤
          (R ^ 2 / W ^ 2) * commonFrequencyConductorLength R harmonic shortTop beta
            (commonFrequencyConductorLogWidth length) (commonFrequencyMinimumConductor length) / (head : ℝ) := by
  clear lengthUpper
  exact commonFrequency_actual_high_conductor_totals_full lengthLower headDvd shortTopNonneg betaNonneg

#print axioms commonFrequency_actual_high_conductor_totals_full
#print axioms commonFrequency_highU_reciprocal_le
#print axioms commonFrequency_actual_high_conductor_totals

end

end ChenSections.MiddleRevised
