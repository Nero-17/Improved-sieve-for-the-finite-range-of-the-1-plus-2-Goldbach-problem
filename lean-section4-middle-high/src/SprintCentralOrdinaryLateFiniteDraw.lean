import SprintCentralOrdinaryLateTriplePrice
import SprintCentralOrdinaryPhysicalFibers
import SprintCentralOrdinaryEulerVolume
import SprintCentralOrdinaryWeightedDraw

namespace UnifiedSievePilot

open Finset Real ChenSections
open scoped BigOperators

noncomputable section

def centralOrdinaryLastDrawCutoff (length : ℝ) (prime : ℕ) (draw : ℝ) : ℝ :=
  exp (((19 / 40) / 0.998529) * length -
    (tailLastPrimeLabel prime : ℝ) /
      (1 - (centralLastPrimeDensity prime : ℝ) * draw))

theorem centralOrdinary_late_drawCutoff_log {length draw : ℝ} {group : Fin 3} {prime : ℕ}
    (member : prime ∈ centralLastPrimeGroup group) (unit : 0 ≤ draw ∧ draw ≤ 1) :
    ((19 / 40) / 0.998529) * length - (centralLastPrimeMaxCharge prime : ℝ) ≤
      log (centralOrdinaryLastDrawCutoff length prime draw) := by
  have large : (11 : ℝ) ≤ prime := by exact_mod_cast (centralLast_group_physical member).2.1
  have diffPositive : 0 < (prime : ℝ) - 1 := by linarith only [large]
  have density : (centralLastPrimeDensity prime : ℝ) = 1 / ((prime : ℝ) - 1) := by
    unfold centralLastPrimeDensity
    push_cast
    rfl
  have initialPositive : 0 < 1 - (centralLastPrimeDensity prime : ℝ) := by
    rw [density]
    exact sub_pos.mpr ((div_lt_one diffPositive).mpr (by linarith only [large]))
  have order : 1 - (centralLastPrimeDensity prime : ℝ) ≤
      1 - (centralLastPrimeDensity prime : ℝ) * draw := by
    rw [density]
    apply sub_le_sub_left
    exact mul_le_of_le_one_right (by positivity) unit.2
  have chargePositive : (0 : ℝ) < tailLastPrimeLabel prime := by
    rw [centralLastPrime_label_eq]
    exact div_pos (by norm_num) (mul_pos (by norm_num) (ordinaryPrimeVolumeBefore_pos _))
  have compared := div_le_div_of_nonneg_left chargePositive.le initialPositive order
  unfold centralOrdinaryLastDrawCutoff
  rw [log_exp]
  apply sub_le_sub_left _ _
  exact compared.trans_eq (by unfold centralLastPrimeMaxCharge; push_cast; rfl)

theorem centralOrdinary_late_drawCutoff_tested [GeneralizedRiemannHypothesis] {N mark last : ℕ}
    (lower : 108 ≤ log (N : ℝ)) (markPositive : 0 < mark)
    (sample : ℕ → ℝ) (unit : ∀ p, 0 ≤ sample p ∧ sample p ≤ 1)
    {word : List ℕ} (member : word ∈ tailDistributionPreviousFiber N mark last sample) :
    ((mark * word.prod : ℕ) : ℝ) ≤ centralOrdinaryLastDrawCutoff (log (N : ℝ)) last (sample last) := by
  have bound := (centralOrdinary_latePhysicalFiber_cutoffs lower markPositive sample unit member).1
  unfold centralOrdinaryLastDrawCutoff
  rw [centralLastPrime_label_eq]
  unfold centralLastPrimeDensity
  push_cast
  rw [show (1 : ℝ) - 1 / ((last : ℝ) - 1) * sample last =
    1 - sample last / ((last : ℝ) - 1) by ring]
  push_cast at bound
  exact bound

theorem centralOrdinary_late_drawCutoff_gates [GeneralizedRiemannHypothesis] {N last : ℕ}
    (lower : 108 ≤ log (N : ℝ)) (lastLarge : 11 ≤ last)
    (sample : ℕ → ℝ) (unit : ∀ p, 0 ≤ sample p ∧ sample p ≤ 1) :
    exp (((19 / 40) * log (N : ℝ) - 3 * ordinaryPhysicalLabel (log (N : ℝ)) sample last) / 0.998529) ≤
      centralOrdinaryLastDrawCutoff (log (N : ℝ)) last (sample last) := by
  have lastReal : (11 : ℝ) ≤ last := by exact_mod_cast lastLarge
  have primeDenom : 0 < (last : ℝ) - 1 := by linarith only [lastReal]
  have survival : 0 < 1 - sample last / ((last : ℝ) - 1) :=
    sub_pos.mpr ((div_lt_one primeDenom).mpr (by linarith only [lastReal, (unit last).2]))
  let length := log (N : ℝ)
  have lengthPositive : 0 < (3 / 32) * length := by dsimp only [length]; linarith only [lower]
  have volume := (div_le_iff₀ lengthPositive).mp (centralOrdinary_markedVolume_ge_7403 lower)
  have combine :
      (0.7397 : ℝ) /
        (0.9987 * ordinaryPrimeVolumeBefore (last : ℝ) * (1 - sample last / ((last : ℝ) - 1))) ≤
        ordinaryPhysicalLabel length sample last / 0.998529 := by
    let denominator := ordinaryPrimeVolumeBefore (last : ℝ) * (1 - sample last / ((last : ℝ) - 1))
    have positive : 0 < denominator := mul_pos (ordinaryPrimeVolumeBefore_pos _) survival
    unfold ordinaryPhysicalLabel
    rw [show (0.9987 : ℝ) * ordinaryPrimeVolumeBefore (last : ℝ) * (1 - sample last / ((last : ℝ) - 1)) =
      0.9987 * denominator by unfold denominator; ring]
    rw [div_div]
    calc
      _ ≤ (0.7397 : ℝ) / (denominator * 0.998529) :=
        div_le_div_of_nonneg_left (by norm_num) (mul_pos positive (by norm_num))
          (by nlinarith only [positive])
      _ ≤ _ := div_le_div_of_nonneg_right (by nlinarith only [volume]) (by positivity)
  unfold centralOrdinaryLastDrawCutoff
  rw [centralLastPrime_label_eq]
  unfold centralLastPrimeDensity
  push_cast
  apply exp_le_exp.mpr
  rw [show (1 : ℝ) - 1 / ((last : ℝ) - 1) * sample last = 1 - sample last / ((last : ℝ) - 1) by ring]
  rw [show ((3 * 0.7397 : ℝ) / (0.9987 * ordinaryPrimeVolumeBefore (last : ℝ))) /
      (1 - sample last / ((last : ℝ) - 1)) =
      3 * (0.7397 / (0.9987 * ordinaryPrimeVolumeBefore (last : ℝ) *
        (1 - sample last / ((last : ℝ) - 1)))) by rw [div_div]; ring]
  change ((19 / 40) * length - 3 * ordinaryPhysicalLabel length sample last) / 0.998529 ≤
    (19 / 40) / 0.998529 * length -
      3 * (0.7397 / (0.9987 * ordinaryPrimeVolumeBefore (last : ℝ) *
        (1 - sample last / ((last : ℝ) - 1))))
  rw [show ((19 / 40) * length - 3 * ordinaryPhysicalLabel length sample last) / 0.998529 =
    (19 / 40) / 0.998529 * length - 3 * (ordinaryPhysicalLabel length sample last / 0.998529) by ring]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left combine (by norm_num)) _

#print axioms centralOrdinary_late_drawCutoff_log
#print axioms centralOrdinary_late_drawCutoff_tested
#print axioms centralOrdinary_late_drawCutoff_gates

end
end UnifiedSievePilot
