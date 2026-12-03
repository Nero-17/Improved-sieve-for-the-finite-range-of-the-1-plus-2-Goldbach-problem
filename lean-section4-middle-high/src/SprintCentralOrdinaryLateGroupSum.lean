import SprintCentralOrdinaryLateFiniteActual
import SprintCentralOrdinaryLateEnvelope
import Batteries.Tactic.OpenPrivate

namespace UnifiedSievePilot

open Finset Real
open scoped Classical BigOperators

open private centralOrdinary_primeEnvelope_antitone centralOrdinary_primeEnvelope_nonneg
  from SprintCentralOrdinaryTriplePairs
open private centralOrdinary_lateGroup_charge_upper centralOrdinary_lateGroup_harmonic_upper
  centralOrdinary_lateGroup_baseline from SprintCentralOrdinaryLateGroup

noncomputable section

private theorem centralOrdinary_lateGroup_order {length : ℝ} {group : Fin 3} {p : ℕ}
    (member : p ∈ centralLastPrimeGroup group) :
    centralOrdinaryLateTripleLevel length (centralLastPrimeMaxCharge (centralLastPrimeGroupRight group) : ℝ) ≤
      centralOrdinaryLateTripleLevel length (centralLastPrimeMaxCharge p : ℝ) := by
  have ordered := (centralLast_group_charge_coordinates member).2
  unfold centralOrdinaryLateTripleLevel
  linarith only [ordered]

theorem centralOrdinary_late_finitePrice_nonnegative {length : ℝ} {group : Fin 3} {p : ℕ}
    (lower : 108 ≤ length) (member : p ∈ centralLastPrimeGroup group) :
    0 ≤ centralOrdinaryLateFinitePrice length group p := by
  have lengthPositive : 0 < length := by linarith only [lower]
  have level := centralOrdinary_late_finite_level_bounds lower member
  have levelPositive : 0 < centralOrdinaryLateTripleLevel length (centralLastPrimeMaxCharge p : ℝ) := by
    linarith only [level, lower]
  have chargeCap := (centralLast_group_charge_coordinates member).2.trans
    (centralOrdinary_lateGroup_charge_upper group)
  have relativeLarge : 4 < ((19 / 40) / 0.998529) * length - (centralLastPrimeMaxCharge p : ℝ) := by
    linarith only [lower, chargeCap]
  have reciprocalCap := (centralLast_group_reciprocal_coordinates member).2.trans
    ((centralOrdinary_lateGroup_harmonic_upper group).trans (centralOrdinary_lateGroup_baseline lower))
  have coshNonnegative :
      0 ≤ sprintTailCoshRemainder (log ((3 / 32) * length) + 0.26282 - (tailLastPrimeReciprocalPrefix p : ℝ)) := by
    rcases eq_or_lt_of_le (sub_nonneg.mpr reciprocalCap) with zero | positive
    · rw [← zero]; simp [sprintTailCoshRemainder]
    · exact (sprintTailCoshRemainder_pos positive).le
  have rankPrice : 0 ≤ centralOrdinaryLateRankFivePrice length p := by
    unfold centralOrdinaryLateRankFivePrice centralOrdinaryLateChargePrice
    dsimp only
    exact add_nonneg (exp_pos _).le (mul_nonneg
      (add_nonneg (mul_nonneg (by norm_num) (centralOrdinary_logCountPrice_nonnegative relativeLarge)) (by positivity))
      coshNonnegative)
  have markPrice : 0 ≤ centralOrdinaryLateLargeMarkPrice length group p := by
    unfold centralOrdinaryLateLargeMarkPrice
    split <;> positivity
  have elementary : 0 ≤ centralOrdinaryLateElementaryPrice length (centralLastPrimeMaxCharge p : ℝ) := by
    have shortPositive : 0 < (3 / 32 : ℝ) * length := by positivity
    unfold centralOrdinaryLateElementaryPrice
    dsimp only
    exact add_nonneg
      (div_nonneg (mul_nonneg (exp_pos _).le (pow_nonneg (centralOrdinary_primeEnvelope_nonneg shortPositive) 3)) (by norm_num))
      (div_nonneg (mul_nonneg (mul_nonneg (exp_pos _).le (centralOrdinary_primeEnvelope_nonneg levelPositive))
        (sq_nonneg _)) (by norm_num))
  exact add_nonneg (add_nonneg rankPrice markPrice) elementary

private theorem centralOrdinary_lateGroup_elementary_bound {length : ℝ} (lower : 108 ≤ length) (group : Fin 3) :
    let right := centralLastPrimeGroupRight group
    let charge (p : ℕ) := (centralLastPrimeMaxCharge p : ℝ)
    let elementary (p : ℕ) := exp (-(((19 / 40) / 0.998529) * length - charge p) / 2) +
      centralOrdinaryLateElementaryPrice length (charge p)
    (∑ p ∈ centralLastPrimeGroup group, centralLastPrimeAveragedMass p * elementary p) ≤
      (centralLastPrimeGroupCap group : ℝ) * elementary right := by
  intro right charge elementary
  have lengthPositive : 0 < length := by linarith only [lower]
  have shortPositive : 0 < (3 / 32 : ℝ) * length := by positivity
  have levelPositive : 0 < centralOrdinaryLateTripleLevel length (charge right) := by
    have q := centralOrdinary_lateTriple_positive lower group
    change (3 / 32) * length ≤ centralOrdinaryLateTripleLevel length (charge right) at q
    linarith only [q, lower]
  have shortNonnegative := centralOrdinary_primeEnvelope_nonneg shortPositive
  have rightPositive : 0 ≤ elementary right := by
    unfold elementary centralOrdinaryLateElementaryPrice
    dsimp only
    exact add_nonneg (exp_pos _).le (add_nonneg
      (div_nonneg (mul_nonneg (exp_pos _).le (pow_nonneg shortNonnegative _)) (by norm_num))
      (div_nonneg (mul_nonneg (mul_nonneg (exp_pos _).le (centralOrdinary_primeEnvelope_nonneg levelPositive))
        (sq_nonneg _)) (by norm_num)))
  calc
    _ ≤ ∑ p ∈ centralLastPrimeGroup group, centralLastPrimeAveragedMass p * elementary right := by
      apply sum_le_sum
      intro p member
      apply mul_le_mul_of_nonneg_left _ (centralLast_group_mass_nonnegative member)
      have ordered : charge p ≤ charge right := (centralLast_group_charge_coordinates member).2
      have endpointOrder := centralOrdinary_lateGroup_order (length := length) member
      unfold elementary centralOrdinaryLateElementaryPrice
      dsimp only
      refine add_le_add (exp_le_exp.mpr (by linarith only [ordered])) (add_le_add ?_ ?_)
      · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
          (exp_le_exp.mpr (by linarith only [ordered])) (pow_nonneg shortNonnegative _)) (by norm_num)
      · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (centralOrdinary_primeEnvelope_antitone levelPositive endpointOrder) (exp_pos _).le)
          (sq_nonneg _)) (by norm_num)
    _ = (∑ p ∈ centralLastPrimeGroup group, centralLastPrimeAveragedMass p) * elementary right := by rw [sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (centralLastPrimeGroup_moments group).1 rightPositive

def centralOrdinaryLateGroupRealPrice (length : ℝ) (group : Fin 3) : ℝ :=
  let right := centralLastPrimeGroupRight group
  let charge (p : ℕ) := (centralLastPrimeMaxCharge p : ℝ)
  let reciprocal (p : ℕ) := log ((3 / 32) * length) + 0.26282 - (tailLastPrimeReciprocalPrefix p : ℝ)
  let level (p : ℕ) := centralOrdinaryLateTripleLevel length (charge p)
  let width := (((19 / 40) / 0.998529 - 21 / 80) / 3) * length
  let weight := (centralLastPrimeGroupWeight group : ℝ)
  let mean (f : ℕ → ℝ) :=
    (1 - weight) * f (centralLastPrimeGroupLeft group) + weight * f right
  (centralLastPrimeGroupCap group : ℝ) *
      (mean (fun p => centralOrdinaryLateChargePrice length (charge p)) *
        mean (fun p => sprintTailCoshRemainder (reciprocal p))) +
    (if centralOrdinaryLateActivePair length group then
      (1.1 * 3 * (if group = 0 then 25 else 60) / 4) *
        centralOrdinaryPrimeEnvelope width^2 * exp (-width) / level right
    else
      (centralLastPrimeGroupCap group : ℝ) / 4 *
        (mean (fun p => 1 / level p) * mean (fun p => reciprocal p^2))) +
    (centralLastPrimeGroupCap group : ℝ) *
      (exp (-(((19 / 40) / 0.998529) * length - charge right) / 2) +
        centralOrdinaryLateElementaryPrice length (charge right))

/-- Weighted finite-prime convolution from the physical draw is paid
by the three directed endpoint group prices. -/
theorem centralOrdinary_late_group_weighted_bound {length : ℝ} (lower : 108 ≤ length) (group : Fin 3) :
    (∑ p ∈ centralLastPrimeGroup group, centralLastPrimeAveragedMass p * centralOrdinaryLateFinitePrice length group p)
      ≤ centralOrdinaryLateGroupRealPrice length group := by
  have rank := centralOrdinary_lateGroup_rank_price lower group
  have elementary := centralOrdinary_lateGroup_elementary_bound lower group
  have marked :
      (∑ p ∈ centralLastPrimeGroup group, centralLastPrimeAveragedMass p *
        centralOrdinaryLateLargeMarkPrice length group p) ≤
      (let right := centralLastPrimeGroupRight group
        let reciprocal (p : ℕ) := log ((3 / 32) * length) + 0.26282 - (tailLastPrimeReciprocalPrefix p : ℝ)
        let level (p : ℕ) := centralOrdinaryLateTripleLevel length (centralLastPrimeMaxCharge p : ℝ)
        let width := (((19 / 40) / 0.998529 - 21 / 80) / 3) * length
        let weight := (centralLastPrimeGroupWeight group : ℝ)
        let mean (f : ℕ → ℝ) :=
          (1 - weight) * f (centralLastPrimeGroupLeft group) + weight * f right
        if centralOrdinaryLateActivePair length group then
          (1.1 * 3 * (if group = 0 then 25 else 60) / 4) *
            centralOrdinaryPrimeEnvelope width^2 * exp (-width) / level right
        else
          (centralLastPrimeGroupCap group : ℝ) / 4 *
            (mean (fun p => 1 / level p) * mean (fun p => reciprocal p^2))) := by
    by_cases active : centralOrdinaryLateActivePair length group
    · have firstTwo : group = 0 ∨ group = 1 := active.imp id And.left
      simpa only [centralOrdinaryLateLargeMarkPrice, if_pos active] using
        centralOrdinary_lateGroup_sharp_price lower group firstTwo
    · simpa only [centralOrdinaryLateLargeMarkPrice, if_neg active] using
        centralOrdinary_lateGroup_harmonic_price lower group
  refine (le_of_eq ?_).trans (add_le_add (add_le_add rank marked) elementary)
  rw [← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro p _
  unfold centralOrdinaryLateFinitePrice centralOrdinaryLateRankFivePrice
  ring

#print axioms centralOrdinary_late_finitePrice_nonnegative
#print axioms centralOrdinary_late_group_weighted_bound

end
end UnifiedSievePilot
