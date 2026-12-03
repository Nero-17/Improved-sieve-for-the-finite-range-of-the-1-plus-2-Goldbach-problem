import SprintCentralOrdinaryEarlyPhysicalFibers
import SprintCentralOrdinaryWeightedDraw
import SprintCentralOrdinaryGroupCoordinates

namespace UnifiedSievePilot

open Finset Real ChenSections
open scoped BigOperators

noncomputable section

def centralOrdinaryEarlyDrawCutoff (length : ℝ) (prime : ℕ) (draw : ℝ) : ℝ :=
  exp (((19 / 40) / 0.9963) * length -
    (tailLastPrimeLabel prime : ℝ) /
      (1 - (centralLastPrimeDensity prime : ℝ) * draw))

theorem centralOrdinary_early_drawCutoff_log {length draw : ℝ} {prime : ℕ}
    (member : prime ∈ tailLastPrimeFinite) (unit : 0 ≤ draw ∧ draw ≤ 1) :
    ((19 / 40) / 0.9963) * length - (centralLastPrimeMaxCharge prime : ℝ) ≤
      log (centralOrdinaryEarlyDrawCutoff length prime draw) := by
  have large : (11 : ℝ) ≤ prime := by exact_mod_cast (mem_filter.mp member).2.1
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
  unfold centralOrdinaryEarlyDrawCutoff
  rw [log_exp]
  apply sub_le_sub_left _ _
  exact compared.trans_eq (by unfold centralLastPrimeMaxCharge; push_cast; rfl)

theorem centralOrdinary_early_drawCutoff_tested [GeneralizedRiemannHypothesis] {N mark last : ℕ}
    (lower : 90 ≤ log (N : ℝ)) (upper : log (N : ℝ) ≤ 108) (markPositive : 0 < mark)
    (sample : ℕ → ℝ) (unit : ∀ p, 0 ≤ sample p ∧ sample p ≤ 1)
    {word : List ℕ} (member : word ∈ tailDistributionPreviousFiber N mark last sample) :
    ((mark * word.prod : ℕ) : ℝ) ≤ centralOrdinaryEarlyDrawCutoff (log (N : ℝ)) last (sample last) := by
  have bound := (centralOrdinary_earlyPhysicalFiber_cutoffs lower upper markPositive sample unit member).1
  unfold centralOrdinaryEarlyDrawCutoff
  rw [centralLastPrime_label_eq]
  unfold centralLastPrimeDensity
  push_cast
  rw [show (1 : ℝ) - 1 / ((last : ℝ) - 1) * sample last =
    1 - sample last / ((last : ℝ) - 1) by ring]
  push_cast at bound
  exact bound

#print axioms centralOrdinary_early_drawCutoff_log
#print axioms centralOrdinary_early_drawCutoff_tested

theorem centralOrdinary_early_drawCharge_le_label {length : ℝ} {r : ℕ}
    (lower : 90 ≤ length) (upper : length ≤ 108) (rSupport : r ∈ tailLastPrimeFinite)
    (sample : ℕ → ℝ) (draw : 0 ≤ sample r ∧ sample r ≤ 1) :
    (tailLastPrimeLabel r : ℝ) / (1 - (centralLastPrimeDensity r : ℝ) * sample r) ≤
      3 * ordinaryPhysicalLabel length sample r / 0.9963 := by
  have lastLarge : (11 : ℝ) ≤ r := by exact_mod_cast (mem_filter.mp rSupport).2.1
  have survival : 0 < 1 - sample r / ((r : ℝ) - 1) := by
    apply sub_pos.mpr ((div_lt_one (by linarith only [lastLarge])).mpr _)
    linarith only [draw.2, lastLarge]
  let denominator := ordinaryPrimeVolumeBefore (r : ℝ) * (1 - sample r / ((r : ℝ) - 1))
  have denominatorPositive : 0 < denominator := mul_pos (ordinaryPrimeVolumeBefore_pos _) survival
  obtain ⟨cutoffLower, cutoffUpper⟩ := centralOrdinaryLabel_cutoff_bounds lower upper
  have volume := centralOrdinaryLabel_volume cutoffLower (cutoffUpper.trans (by norm_num))
  rw [log_exp] at volume
  have strong : (0.7397 : ℝ) / denominator ≤ ordinaryPhysicalLabel length sample r := by
    unfold ordinaryPhysicalLabel
    exact div_le_div_of_nonneg_right (by linarith only [volume]) denominatorPositive.le
  rw [centralLastPrime_label_eq]
  unfold centralLastPrimeDensity
  push_cast
  rw [show (1 : ℝ) - 1 / ((r : ℝ) - 1) * sample r =
    1 - sample r / ((r : ℝ) - 1) by ring, div_div]
  calc
    _ = (3 * 0.7397 : ℝ) / (0.9987 * denominator) := by unfold denominator; ring
    _ ≤ (3 * 0.7397 : ℝ) / (0.9963 * denominator) :=
      div_le_div_of_nonneg_left (by norm_num) (mul_pos (by norm_num) denominatorPositive)
        (mul_le_mul_of_nonneg_right (by norm_num) denominatorPositive.le)
    _ = 3 * (0.7397 / denominator) / 0.9963 := by
      field_simp [denominatorPositive.ne'] <;> ring
    _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left strong (by norm_num)) (by norm_num)

#print axioms centralOrdinary_early_drawCharge_le_label

end
end UnifiedSievePilot
