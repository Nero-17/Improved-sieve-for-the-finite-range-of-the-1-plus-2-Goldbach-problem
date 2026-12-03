import ChenSections.SectionFourProgressionQuadraticIndividual

namespace ChenSections.SectionFour

open Real Finset LowerOrdinaryProof PrimitiveCharacters SquarefreeCharacters SectionFourProgression
open scoped Classical BigOperators

noncomputable section

local instance {M : ℕ} [NeZero M] (χ : DirichletCharacter ℂ M) :
    NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩

/-- Appendix A.9 at the low and central progression levels. The entire secondary
charge is paid by the negative sixteenth in the primitive estimate. -/
theorem ordinaryShapePrunedQuadratic_individual [GeneralizedRiemannHypothesis] {N M : ℕ}
    [NeZero M] (χ : DirichletCharacter ℂ M) (pruned : Finset ℕ) (prime : ∀ p ∈ pruned, p.Prime)
    (prunedCount : pruned.card ≤ 25001) (left : 42.83 ≤ log (N : ℝ)) (right : log (N : ℝ) ≤ 112)
    (level : log (M : ℝ) ≤ 120) :
    ‖prunedQuadraticColumn N M pruned χ - (if χ = 1 then (N : ℂ) / 6 else 0)‖ ≤
      sqrt N * ((50 / 193) * log (χ.conductor : ℝ) + (if χ = 1 then 3 / 5 else 0)) := by
  have NPositive : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at left)
  have NRealPositive : (0 : ℝ) < N := Nat.cast_pos.mpr NPositive
  have sqrtEq : sqrt (N : ℝ) = exp (log (N : ℝ) / 2) := by
    rw [sqrt_eq_rpow, rpow_def_of_pos NRealPositive]
    congr 1
    ring
  have sqrtLower : (2.7 : ℝ)^21 ≤ sqrt N := by
    calc
      _ ≤ exp (1 : ℝ)^21 := pow_le_pow_left₀ (by norm_num) (by linarith only [exp_one_gt_d9]) _
      _ = exp (21 : ℝ) := by rw [← exp_nat_mul]; norm_num
      _ ≤ _ := by rw [sqrtEq]; exact exp_le_exp.mpr (by linarith only [left])
  have size : (4096 : ℝ) ≤ N := by
    have lower : (64 : ℝ) ≤ sqrt N := (by norm_num : (64 : ℝ) ≤ 2.7^21).trans sqrtLower
    simpa only [show (64 : ℝ)^2 = 4096 by norm_num, sq_sqrt (Nat.cast_nonneg N)] using
      pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 64) lower 2
  have conductorLevel : log (χ.conductor : ℝ) ≤ log (M : ℝ) :=
    log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero χ.conductor_ne_zero)) (by
      exact_mod_cast Nat.le_of_dvd (NeZero.pos M) χ.conductor_dvd_level)
  have primitive := quadratic_primitive_of_log_add_le χ.primitiveCharacter χ.primitiveCharacter_isPrimitive
    left
    (show log (χ.conductor : ℝ) + 23 ≤ (N : ℝ) by linarith only [conductorLevel, level, size])
  simp only [← χ.eq_one_iff_conductor_eq_one] at primitive
  have cutLoss := pruned_quadratic_loss NPositive pruned prime χ
  have unionCount : (((N.primeFactors ∪ M.primeFactors) ∪ pruned).card : ℝ) ≤
      N.primeFactors.card + M.primeFactors.card + pruned.card := by
    exact_mod_cast (Finset.card_union_le ..).trans
      (Nat.add_le_add_right (Finset.card_union_le ..) _)
  have prunedReal : (pruned.card : ℝ) ≤ 25001 := by exact_mod_cast prunedCount
  have count : (((N.primeFactors ∪ M.primeFactors) ∪ pruned).card : ℝ) ≤ 224 + 240 + 25001 := by
    linarith only [unionCount, prunedReal, right, level, UpperProduct.primeFactors_card_le N NPositive.ne',
      UpperProduct.primeFactors_card_le M (NeZero.ne M)]
  have fee : 2 + (((N.primeFactors ∪ M.primeFactors) ∪ pruned).card : ℝ) * log (N : ℝ) / 4 ≤ sqrt N / 16 := by
    have score := mul_le_mul count right (show 0 ≤ log (N : ℝ) by linarith only [left]) (by norm_num)
    have absorb : (750000 : ℝ) ≤ sqrt N / 16 := (by norm_num : (750000 : ℝ) ≤ 2.7^21 / 16).trans
      (div_le_div_of_nonneg_right sqrtLower (by norm_num))
    linarith only [score, absorb]
  have triangle := norm_sub_le_norm_sub_add_norm_sub (prunedQuadraticColumn N M pruned χ)
    (fullColumn N χ.conductor χ.primitiveCharacter) (if χ = 1 then (N : ℂ) / 6 else 0)
  linarith only [triangle, cutLoss, primitive, fee]

#print axioms ordinaryShapePrunedQuadratic_individual

end

end ChenSections.SectionFour
