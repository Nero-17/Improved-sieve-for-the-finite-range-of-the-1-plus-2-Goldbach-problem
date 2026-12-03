import SprintCentralOrdinaryLateGroup
import SprintCentralOrdinaryTriplePairs
import Batteries.Tactic.OpenPrivate

namespace UnifiedSievePilot

open Finset Real Set
open scoped BigOperators

open private centralOrdinary_lateGroup_charge_upper centralOrdinary_lateGroup_harmonic_upper
  centralOrdinary_lateGroup_baseline from SprintCentralOrdinaryLateGroup

noncomputable section

def centralOrdinaryLateTripleLevel (length charge : ℝ) : ℝ :=
  (((19 / 40) / 0.998529) - 2 * (3 / 32)) * length - charge - 4

theorem centralOrdinary_lateTriple_positive {length : ℝ} (lower : 108 ≤ length) (group : Fin 3) :
    (3 / 32) * length ≤ centralOrdinaryLateTripleLevel length
      (centralLastPrimeMaxCharge (centralLastPrimeGroupRight group) : ℝ) := by
  unfold centralOrdinaryLateTripleLevel
  linarith only [lower, centralOrdinary_lateGroup_charge_upper group]

theorem centralOrdinary_lateGroup_harmonic_price {length : ℝ} (lower : 108 ≤ length) (group : Fin 3) :
    let reciprocal (p : ℕ) := log ((3 / 32) * length) + 0.26282 - (tailLastPrimeReciprocalPrefix p : ℝ)
    let level (p : ℕ) := centralOrdinaryLateTripleLevel length (centralLastPrimeMaxCharge p : ℝ)
    let weight := (centralLastPrimeGroupWeight group : ℝ)
    let mean (f : ℕ → ℝ) :=
      (1 - weight) * f (centralLastPrimeGroupLeft group) + weight * f (centralLastPrimeGroupRight group)
    (∑ p ∈ centralLastPrimeGroup group, centralLastPrimeAveragedMass p * (reciprocal p ^ 2 / (4 * level p))) ≤
      (centralLastPrimeGroupCap group : ℝ) / 4 * (mean (fun p => 1 / level p) * mean (fun p => reciprocal p ^ 2)) := by
  intro reciprocal level weight mean
  let endpoint := (((19 / 40) / 0.998529 : ℝ) - 2 * (3 / 32)) * length - 4
  have chargeRoom :
      (centralLastPrimeMaxCharge (centralLastPrimeGroupRight group) : ℝ) < endpoint := by
    have positive := centralOrdinary_lateTriple_positive lower group
    unfold endpoint centralOrdinaryLateTripleLevel at *
    linarith only [positive, lower]
  have harmonicRoom :
      (tailLastPrimeReciprocalPrefix (centralLastPrimeGroupRight group) : ℝ) ≤
        log ((3 / 32) * length) + 0.26282 :=
    (centralOrdinary_lateGroup_harmonic_upper group).trans (centralOrdinary_lateGroup_baseline lower)
  have estimate := centralLast_group_product_of_convex group (fun charge => 1 / (endpoint - charge))
    (fun prefixMass => (log ((3 / 32) * length) + 0.26282 - prefixMass)^2)
    (centralOrdinary_inverseGap_convex chargeRoom) (centralOrdinary_inverseGap_monotone chargeRoom)
    (fun charge hi => div_nonneg (by norm_num) (sub_nonneg.mpr (hi.2.trans chargeRoom.le)))
    centralOrdinary_squareDeficit_convex (centralOrdinary_squareDeficit_antitone harmonicRoom)
    (fun x _ => sq_nonneg _)
  have altered (p : ℕ) : endpoint - (centralLastPrimeMaxCharge p : ℝ) = level p := by
    unfold endpoint level centralOrdinaryLateTripleLevel
    ring
  simp only [Function.comp_apply, altered] at estimate
  change (∑ p ∈ centralLastPrimeGroup group, centralLastPrimeAveragedMass p * (1 / level p * reciprocal p^2)) ≤
      (centralLastPrimeGroupCap group : ℝ) * (mean (fun p => 1 / level p) * mean (fun p => reciprocal p^2)) at estimate
  have divided := div_le_div_of_nonneg_right estimate (show (0 : ℝ) ≤ 4 by norm_num)
  convert divided using 1
  · rw [sum_div]
    exact sum_congr rfl (fun _ _ => by ring)
  · ring

theorem centralOrdinary_lateGroup_sharp_price {length : ℝ} (lower : 108 ≤ length)
    (group : Fin 3) (active : group = 0 ∨ group = 1) :
    let width := (((19 / 40) / 0.998529 - 21 / 80) / 3) * length
    let level (p : ℕ) := centralOrdinaryLateTripleLevel length (centralLastPrimeMaxCharge p : ℝ)
    (∑ p ∈ centralLastPrimeGroup group,
      centralLastPrimeAveragedMass p *
        ((1.1 * 3 / 4) * exp ((centralLastPrimeMaxCharge p : ℝ) - width) *
          centralOrdinaryPrimeEnvelope width^2 / level p)) ≤
      (1.1 * 3 * (if group = 0 then 25 else 60) / 4) *
        centralOrdinaryPrimeEnvelope width^2 * exp (-width) / level (centralLastPrimeGroupRight group) := by
  intro width level
  let right := centralLastPrimeGroupRight group
  let charge (p : ℕ) := (centralLastPrimeMaxCharge p : ℝ)
  have positive : 0 < level right := by
    have base := centralOrdinary_lateTriple_positive lower group
    dsimp only [level, right]
    linarith only [base, lower]
  have exponentMoments :
      (∑ p ∈ centralLastPrimeGroup group, centralLastPrimeAveragedMass p * exp (charge p)) ≤
        (if group = 0 then 25 else 60) := by
    rcases active with zero | one
    · subst group
      simpa [charge] using centralLastPrimeGroup_exp_moments.1
    · subst group
      simpa [charge] using centralLastPrimeGroup_exp_moments.2
  let common := ((1.1 * 3 / 4) * centralOrdinaryPrimeEnvelope width^2 * exp (-width)) / level right
  have nonnegative : 0 ≤ common := by unfold common; positivity
  calc
    _ ≤ ∑ p ∈ centralLastPrimeGroup group,
        (centralLastPrimeAveragedMass p * exp (charge p)) * common := by
      apply sum_le_sum
      intro p member
      have upper := (centralLast_group_charge_coordinates member).2
      have ordered : level right ≤ level p := by
        dsimp only [level, centralOrdinaryLateTripleLevel, charge, right]
        linarith only [upper]
      rw [exp_sub]
      have compare : (1.1 * 3 / 4) * (exp (charge p) / exp width) *
          centralOrdinaryPrimeEnvelope width^2 / level p ≤
            (1.1 * 3 / 4) * (exp (charge p) / exp width) *
              centralOrdinaryPrimeEnvelope width^2 / level right :=
        div_le_div_of_nonneg_left (by positivity) positive ordered
      exact (mul_le_mul_of_nonneg_left compare (centralLast_group_mass_nonnegative member)).trans_eq (by
        unfold common
        rw [exp_neg]
        ring)
    _ = (∑ p ∈ centralLastPrimeGroup group, centralLastPrimeAveragedMass p * exp (charge p)) * common := by rw [sum_mul]
    _ ≤ (if group = 0 then 25 else 60) * common := mul_le_mul_of_nonneg_right exponentMoments nonnegative
    _ = _ := by unfold common right; ring

#print axioms centralOrdinary_lateGroup_harmonic_price
#print axioms centralOrdinary_lateGroup_sharp_price

end
end UnifiedSievePilot
