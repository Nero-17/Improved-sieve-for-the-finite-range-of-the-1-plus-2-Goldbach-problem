import SprintCentralOrdinaryGroupKernels
import SprintCentralOrdinaryGroupProducts
import SprintCentralOrdinaryNormalizedCount
import SprintCentralOrdinaryPredecessorMass

namespace UnifiedSievePilot

open Finset Real Set
open scoped BigOperators

noncomputable section

def centralOrdinaryLateChargePrice (length charge : ℝ) : ℝ :=
  1.02 * centralOrdinaryLogCountPrice (((19 / 40) / 0.998529) * length - charge) +
    1 / (2 * ((3 / 32) * length))

private theorem centralOrdinary_lateCharge_convex {length left right : ℝ}
    (ready : right < ((19 / 40) / 0.998529) * length - 4) :
    ConvexOn ℝ (Icc left right) (centralOrdinaryLateChargePrice length) := by
  have inverse := centralOrdinary_inverseGap_convex (left := left)
    (show right < ((19 / 40) / 0.998529) * length by linarith only [ready])
  have shifted := centralOrdinary_inverseGap_convex (left := left) ready
  refine ⟨convex_Icc _ _, ?_⟩
  intro x hx y hy a b aNonneg bNonneg addOne
  have first := inverse.2 hx hy aNonneg bNonneg addOne
  have second := shifted.2 hx hy aNonneg bNonneg addOne
  simp only [smul_eq_mul] at first second ⊢
  unfold centralOrdinaryLateChargePrice centralOrdinaryLogCountPrice
  have decomposition (point : ℝ) :
      (3 / (4 * (((19 / 40) / 0.998529) * length - point)) +
        1 / (4 * (((19 / 40) / 0.998529) * length - point - 4))) =
      (3 / 4) * (1 / (((19 / 40) / 0.998529) * length - point)) +
        (1 / 4) * (1 / ((((19 / 40) / 0.998529) * length - 4) - point)) := by
    rw [show ((19 / 40 : ℝ) / 0.998529) * length - point - 4 =
      ((19 / 40) / 0.998529) * length - 4 - point by ring]
    rw [div_mul_eq_div_div, div_mul_eq_div_div]
    ring
  rw [decomposition, decomposition, decomposition]
  let constant := (1 : ℝ) / (2 * ((3 / 32) * length))
  have constantBlend : a * constant + b * constant = constant := by
    rw [← add_mul, addOne, one_mul]
  dsimp only [constant] at constantBlend
  ring_nf at first second constantBlend ⊢
  linarith only [first, second, constantBlend]

private theorem centralOrdinary_lateCharge_increasing {length left right : ℝ}
    (ready : right < ((19 / 40) / 0.998529) * length - 4) :
    MonotoneOn (centralOrdinaryLateChargePrice length) (Icc left right) := by
  intro x hx y hy ordered
  unfold centralOrdinaryLateChargePrice
  apply add_le_add _ le_rfl
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact centralOrdinary_logCountPrice_antitone (by linarith only [hy.2, ready])
    (sub_le_sub_left ordered _)

private theorem centralOrdinary_lateCharge_nonnegative {length left right : ℝ}
    (lengthPositive : 0 < length) (ready : right < ((19 / 40) / 0.998529) * length - 4)
    (x : ℝ) (member : x ∈ Icc left right) :
    0 ≤ centralOrdinaryLateChargePrice length x := by
  unfold centralOrdinaryLateChargePrice
  exact add_nonneg (mul_nonneg (by norm_num)
    (centralOrdinary_logCountPrice_nonnegative (by linarith only [member.2, ready]))) (by positivity)

set_option maxRecDepth 20000 in
private theorem centralOrdinary_lateGroup_charge_upper (group : Fin 3) :
    (centralLastPrimeMaxCharge (centralLastPrimeGroupRight group) : ℝ) ≤ 16.8 := by
  have exactBound : centralLastPrimeMaxCharge (centralLastPrimeGroupRight group) ≤ (16.8 : ℚ) := by
    fin_cases group <;> decide +kernel
  simpa only [Rat.cast_ofScientific] using (Rat.cast_le (K := ℝ)).mpr exactBound

set_option maxRecDepth 20000 in
private theorem centralOrdinary_lateGroup_harmonic_upper (group : Fin 3) :
    (tailLastPrimeReciprocalPrefix (centralLastPrimeGroupRight group) : ℝ) ≤ 1.99 := by
  have exactBound : tailLastPrimeReciprocalPrefix (centralLastPrimeGroupRight group) ≤ (1.99 : ℚ) := by
    fin_cases group <;> decide +kernel
  simpa only [Rat.cast_ofScientific] using (Rat.cast_le (K := ℝ)).mpr exactBound

private theorem centralOrdinary_lateGroup_baseline {length : ℝ} (lower : 108 ≤ length) :
    (1.99 : ℝ) ≤ log ((3 / 32) * length) + 0.26282 := by
  have logTwo : (0.69 : ℝ) < log 2 := by linarith only [Real.log_two_gt_d9]
  have logEight : log (8 : ℝ) = 3 * log 2 := by
    rw [show (8 : ℝ) = 2^3 by norm_num, log_pow]
    norm_num
  have estimate := log_le_log (by norm_num : (0 : ℝ) < 8)
    (by linarith only [lower] : (8 : ℝ) ≤ (3 / 32) * length)
  linarith only [logTwo, logEight, estimate]

/-- Exact weighted rank-five group cost, with the independent last-prime
means of the published high range rather than a worst interval corner. -/
theorem centralOrdinary_lateGroup_rank_price {length : ℝ} (lower : 108 ≤ length) (group : Fin 3) :
    let angular (p : ℕ) :=
      sprintTailCoshRemainder (log ((3 / 32) * length) + 0.26282 - (tailLastPrimeReciprocalPrefix p : ℝ))
    let weight := (centralLastPrimeGroupWeight group : ℝ)
    let mean (f : ℕ → ℝ) :=
      (1 - weight) * f (centralLastPrimeGroupLeft group) + weight * f (centralLastPrimeGroupRight group)
    (∑ p ∈ centralLastPrimeGroup group, centralLastPrimeAveragedMass p *
        (centralOrdinaryLateChargePrice length (centralLastPrimeMaxCharge p : ℝ) * angular p)) ≤
      (centralLastPrimeGroupCap group : ℝ) *
        (mean (fun p => centralOrdinaryLateChargePrice length (centralLastPrimeMaxCharge p : ℝ)) * mean angular) := by
  intro angular weight mean
  have chargeRoom :
      (centralLastPrimeMaxCharge (centralLastPrimeGroupRight group) : ℝ) <
        ((19 / 40) / 0.998529) * length - 4 := by
    linarith only [lower, centralOrdinary_lateGroup_charge_upper group]
  have harmonicRoom :
      (tailLastPrimeReciprocalPrefix (centralLastPrimeGroupRight group) : ℝ) ≤
        log ((3 / 32) * length) + 0.26282 :=
    (centralOrdinary_lateGroup_harmonic_upper group).trans (centralOrdinary_lateGroup_baseline lower)
  have estimate := centralLast_group_product_of_convex group (centralOrdinaryLateChargePrice length)
    (fun reciprocal => sprintTailCoshRemainder (log ((3 / 32) * length) + 0.26282 - reciprocal))
    (centralOrdinary_lateCharge_convex chargeRoom) (centralOrdinary_lateCharge_increasing chargeRoom)
    (centralOrdinary_lateCharge_nonnegative (by linarith only [lower]) chargeRoom)
    centralOrdinary_coshDeficit_convex (centralOrdinary_coshDeficit_antitone harmonicRoom) (fun x hx => by
      have nonnegative := sub_nonneg.mpr (hx.2.trans harmonicRoom)
      rcases eq_or_lt_of_le nonnegative with zero | positive
      · simp [← zero, sprintTailCoshRemainder]
      · exact (sprintTailCoshRemainder_pos positive).le)
  exact estimate

#print axioms centralOrdinary_lateGroup_rank_price

end
end UnifiedSievePilot
