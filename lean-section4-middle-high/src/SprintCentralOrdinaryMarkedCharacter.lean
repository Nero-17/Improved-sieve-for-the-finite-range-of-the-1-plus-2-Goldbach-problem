import SprintChordMarkedCharacter
import SprintTailDistributionGRH

namespace UnifiedSievePilot

open Finset Real ChenSections ChenSections.SquarefreeCharacters
open scoped Classical

set_option linter.concreteInstances false

noncomputable section

/-- The high marked character average throughout the central and tail ranges. The explicit
secondary term allows a radius-dependent pruning set of any cardinality. -/
theorem sprintCentralOrdinaryMarkedCharacter_error_GRH [GeneralizedRiemannHypothesis] {N mark inner : ℕ}
    [NeZero mark] [NeZero inner]
    (lengthLower : 90 ≤ log (N : ℝ)) (level : log ((mark * inner : ℕ) : ℝ) ≤ (3 / 5) * log (N : ℝ))
    (markLog : 3 ≤ log (mark : ℝ))
    (bases : Finset ℕ) (basesPrime : ∀ p ∈ bases, p.Prime)
    (secondary : 2 + (4 / 5 : ℝ) * (log (N : ℝ)) ^ 2 + (bases.card : ℝ) * log (N : ℝ) / 4 ≤
      sqrt (N : ℝ) / 16)
    (separate : mark.Coprime inner) (markUnit : N.Coprime mark) (innerUnit : N.Coprime inner)
    (χ : DirichletCharacter ℂ inner) :
    ‖sprintChordMarkedCharacterColumn N mark inner bases χ -
        (if χ = 1 then (N : ℂ) / 6 else 0) / (mark.totient : ℂ)‖ ≤
      sqrt (N : ℝ) * ((50 / 193) * (log (mark : ℝ) + log (inner : ℝ))) := by
  have positiveMark : 0 < mark := NeZero.pos mark
  have positiveInner : 0 < inner := NeZero.pos inner
  have positiveLevel : 0 < mark * inner := Nat.mul_pos positiveMark positiveInner
  let _ : NeZero (mark * inner) := ⟨positiveLevel.ne'⟩
  have innerLog : 0 ≤ log (inner : ℝ) := log_nonneg (by exact_mod_cast positiveInner)
  let error := sqrt (N : ℝ) * ((50 / 193) * (log (mark : ℝ) + log (inner : ℝ)))
  have point (ξ : DirichletCharacter ℂ mark) :
      ‖ordinaryPrunedCharacterSum N (mark * inner) bases (glue mark inner (ξ, χ)) -
          (if glue mark inner (ξ, χ) = 1 then (N : ℂ) / 6 else 0)‖ ≤ error := by
    let character := glue mark inner (ξ, χ)
    have signed := ordinary_actual_quadratic_distribution_with_pruning character bases basesPrime
      (show 42.83 ≤ log (N : ℝ) by linarith only [lengthLower]) level
    rw [← ordinaryPrunedCharacterSum_eq] at signed
    have prior : ‖ordinaryPrunedCharacterSum N (mark * inner) bases character -
          (if character = 1 then (N : ℂ) / 6 else 0)‖ ≤
        sqrt (N : ℝ) * ((50 / 193) * log (character.conductor : ℝ) +
          (if character = 1 then 3 / 5 else 0)) := by
      calc
        _ ≤ _ := signed
        _ ≤ _ := by nlinarith only [secondary]
    by_cases principal : character = 1
    · have rateBound : (3 / 5 : ℝ) ≤ (50 / 193) * (log (mark : ℝ) + log (inner : ℝ)) := by
        linarith only [markLog, innerLog]
      simp only [principal, ite_true, DirichletCharacter.conductor_one, Nat.cast_one,
        log_one, mul_zero, zero_add] at prior
      change ‖ordinaryPrunedCharacterSum N (mark * inner) bases character -
        (if character = 1 then (N : ℂ) / 6 else 0)‖ ≤ error
      simp only [principal, ite_true]
      exact prior.trans (mul_le_mul_of_nonneg_left rateBound (sqrt_nonneg _))
    · have conductor : log (character.conductor : ℝ) ≤ log (mark : ℝ) + log (inner : ℝ) := by
        rw [← log_mul (Nat.cast_ne_zero.mpr positiveMark.ne') (Nat.cast_ne_zero.mpr positiveInner.ne'), ← Nat.cast_mul]
        exact log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero character.conductor_ne_zero))
          (by exact_mod_cast Nat.le_of_dvd positiveLevel character.conductor_dvd_level)
      simp only [ite_eq_right principal, add_zero] at prior
      change ‖ordinaryPrunedCharacterSum N (mark * inner) bases character -
        (if character = 1 then (N : ℂ) / 6 else 0)‖ ≤ error
      rw [ite_eq_right principal]
      exact prior.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left conductor (by norm_num)) (sqrt_nonneg _))
  have total :
      ‖sprintChordMarkedCharacterColumn N mark inner bases χ * (mark.totient : ℂ) -
        (if χ = 1 then (N : ℂ) / 6 else 0)‖ ≤ (mark.totient : ℝ) * error := by
    rw [sprintChordMarkedCharacterColumn_centered bases separate markUnit innerUnit]
    calc
      _ ≤ ∑ ξ : DirichletCharacter ℂ mark, error := by
        apply (norm_sum_le _ _).trans
        apply sum_le_sum
        intro ξ _
        rw [norm_mul, norm_star]
        exact (mul_le_of_le_one_left (norm_nonneg _) ((glue mark inner (ξ, χ)).norm_le_one _)).trans (point ξ)
      _ = _ := by
        rw [sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card,
          DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
  have phiPositive : (0 : ℝ) < mark.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr positiveMark)
  have phiNonzero : (mark.totient : ℂ) ≠ 0 := by exact_mod_cast phiPositive.ne'
  apply le_of_mul_le_mul_right _ phiPositive
  nth_rw 1 [← Complex.norm_natCast]
  rw [← norm_mul, sub_mul, div_mul_cancel₀ _ phiNonzero]
  exact total.trans_eq (mul_comm _ _)

#print axioms sprintCentralOrdinaryMarkedCharacter_error_GRH

end

end UnifiedSievePilot
