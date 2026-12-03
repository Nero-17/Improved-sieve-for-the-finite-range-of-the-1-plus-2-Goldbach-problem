import ChenSections.SectionFourProgressionQuadraticIndividual
import Mathlib.Tactic

namespace UnifiedSievePilot

open ChenSections ChenSections.SectionFourProgression

set_option linter.concreteInstances false

/-- The true large pruned columns retain the negative one-sixteenth and charge
the arbitrary finite removal set separately, as required by the Frobenius
character averaging in the ordinary distribution proof. -/
theorem ordinary_actual_quadratic_distribution_with_pruning [GeneralizedRiemannHypothesis]
    {N M : ℕ} [NeZero M] (character : DirichletCharacter ℂ M) (removed : Finset ℕ)
    (removedPrime : ∀ p ∈ removed, p.Prime)
    (lengthLower : 42.83 ≤ Real.log (N : ℝ))
    (level : Real.log (M : ℝ) ≤ 3 / 5 * Real.log N) :
    ‖prunedQuadraticColumn N M removed character -
        (if character = 1 then (N : ℂ) / 6 else 0)‖ ≤
      Real.sqrt N * ((50 / 193) * Real.log (character.conductor : ℝ) - 1 / 16 +
        (if character = 1 then 3 / 5 else 0)) +
        2 + (4 / 5 : ℝ) * (Real.log (N : ℝ)) ^ 2 + (removed.card : ℝ) * Real.log (N : ℝ) / 4 := by
  have NPositive : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at lengthLower)
  have lengthNonnegative : 0 ≤ Real.log (N : ℝ) := by linarith only [lengthLower]
  let _ : NeZero character.conductor := ⟨character.conductor_ne_zero⟩
  have conductorLevel : Real.log (character.conductor : ℝ) ≤ Real.log (M : ℝ) :=
    Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero character.conductor_ne_zero))
      (by exact_mod_cast Nat.le_of_dvd (NeZero.pos M) character.conductor_dvd_level)
  have primitive := quadratic_primitive character.primitiveCharacter character.primitiveCharacter_isPrimitive
    lengthLower (conductorLevel.trans level)
  simp only [← character.eq_one_iff_conductor_eq_one] at primitive
  have cutLoss := pruned_quadratic_loss NPositive removed removedPrime character
  have unionCard : (((N.primeFactors ∪ M.primeFactors) ∪ removed).card : ℝ) ≤
      (N.primeFactors.card : ℝ) + (M.primeFactors.card : ℝ) + (removed.card : ℝ) := by
    exact_mod_cast (Finset.card_union_le ..).trans
      (Nat.add_le_add_right (Finset.card_union_le ..) _)
  have totalCard : (((N.primeFactors ∪ M.primeFactors) ∪ removed).card : ℝ) ≤
      (16 / 5 : ℝ) * Real.log (N : ℝ) + (removed.card : ℝ) := by
    linarith only [unionCard, level, UpperProduct.primeFactors_card_le N NPositive.ne',
      UpperProduct.primeFactors_card_le M (NeZero.ne M)]
  have charge := mul_le_mul_of_nonneg_right totalCard lengthNonnegative
  have triangle := norm_sub_le_norm_sub_add_norm_sub (prunedQuadraticColumn N M removed character)
    (ChenSections.LowerOrdinaryProof.fullColumn N character.conductor character.primitiveCharacter)
    (if character = 1 then (N : ℂ) / 6 else 0)
  nlinarith only [primitive, cutLoss, charge, triangle]

/-- At the late end, the negative sixteenth of the actual primitive character
column pays the entire polynomial secondary term. The volume cost and removal
of the actual finite set of primes are included in the imported estimate. -/
theorem ordinary_actual_quadratic_distribution_of_log_ge_160 [GeneralizedRiemannHypothesis] {N M : ℕ}
    [NeZero M] (character : DirichletCharacter ℂ M) (removed : Finset ℕ)
    (removedPrime : ∀ p ∈ removed, p.Prime) (removedCount : removed.card ≤ 16)
    (lengthLower : 160 ≤ Real.log (N : ℝ))
    (level : Real.log (M : ℝ) ≤ 3 / 5 * Real.log N) :
    ‖prunedQuadraticColumn N M removed character -
        (if character = 1 then (N : ℂ) / 6 else 0)‖ ≤
      Real.sqrt N * ((50 / 193) * Real.log (character.conductor : ℝ) +
        (if character = 1 then 3 / 5 else 0)) := by
  have NPositive : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at lengthLower)
  have NRealPositive : (0 : ℝ) < N := Nat.cast_pos.mpr NPositive
  let length := Real.log (N : ℝ)
  change 160 ≤ length at lengthLower
  have lengthNonnegative : 0 ≤ length := by linarith only [lengthLower]
  have sqrtEq : Real.sqrt (N : ℝ) = Real.exp (length / 2) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos NRealPositive]
    congr 1
    unfold length
    ring
  have taylor := Real.sum_le_exp_of_nonneg (show 0 ≤ length / 2 by positivity) 5
  norm_num [Finset.sum_range_succ, Nat.factorial] at taylor
  have fourthTerm : length ^ 4 / 384 ≤ Real.exp (length / 2) := by
    nlinarith only [taylor, lengthNonnegative, sq_nonneg length,
      pow_nonneg lengthNonnegative 3]
  have distributionCharge : 3 * length ^ 2 + 30 * length + 50 ≤ Real.sqrt N / 16 := by
    have squareLower : 25600 ≤ length ^ 2 := by
      simpa only [show (160 : ℝ) ^ 2 = 25600 by norm_num] using
        pow_le_pow_left₀ (show 0 ≤ (160 : ℝ) by norm_num) lengthLower 2
    have quadraticLarge := mul_nonneg (sub_nonneg.mpr squareLower) (sq_nonneg length)
    have linearLarge := mul_nonneg (sub_nonneg.mpr lengthLower) lengthNonnegative
    rw [sqrtEq]
    nlinarith only [fourthTerm, quadraticLarge, linearLarge, lengthLower]
  have estimate := pruned_quadratic_individual character removed removedPrime removedCount
    (show 42.83 ≤ length by linarith only [lengthLower]) level
  change _ ≤ Real.sqrt (N : ℝ) * _ + (3 * length ^ 2 + 30 * length + 50) at estimate
  nlinarith only [estimate, distributionCharge]

theorem tail_actual_quadratic_distribution [GeneralizedRiemannHypothesis] {N M : ℕ}
    [NeZero M] (character : DirichletCharacter ℂ M) (removed : Finset ℕ)
    (removedPrime : ∀ p ∈ removed, p.Prime) (removedCount : removed.card ≤ 16)
    (lengthLower : 280 ≤ Real.log (N : ℝ))
    (level : Real.log (M : ℝ) ≤ 3 / 5 * Real.log N) :
    ‖prunedQuadraticColumn N M removed character -
        (if character = 1 then (N : ℂ) / 6 else 0)‖ ≤
      Real.sqrt N * ((50 / 193) * Real.log (character.conductor : ℝ) +
        (if character = 1 then 3 / 5 else 0)) :=
  ordinary_actual_quadratic_distribution_of_log_ge_160 character removed removedPrime removedCount
    (by linarith only [lengthLower]) level

end UnifiedSievePilot

#print axioms UnifiedSievePilot.ordinary_actual_quadratic_distribution_with_pruning
#print axioms UnifiedSievePilot.ordinary_actual_quadratic_distribution_of_log_ge_160
#print axioms UnifiedSievePilot.tail_actual_quadratic_distribution
