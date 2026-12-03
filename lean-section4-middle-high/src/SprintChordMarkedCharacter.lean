import SprintLowOrdinaryProgression
import OrdinaryTerminalFourier
import ChenSections.SquarefreeCharacters

namespace UnifiedSievePilot

open Finset Real ChenSections ChenSections.SquarefreeCharacters
open scoped Classical

noncomputable section

set_option linter.concreteInstances false

private theorem sprintChordGlue_apply_nat {mark inner : ℕ}
    (ξ : DirichletCharacter ℂ mark) (χ : DirichletCharacter ℂ inner) (n : ℕ) :
    glue mark inner (ξ, χ) (n : ZMod (mark * inner)) =
      ξ (n : ZMod mark) * χ (n : ZMod inner) := by
  by_cases outerUnit : n.Coprime mark
  · by_cases innerUnit : n.Coprime inner
    · have unit := Nat.isCoprime_iff_coprime.mpr (outerUnit.mul_right innerUnit)
      simpa only [Int.cast_natCast] using glue_apply ξ χ (n : ℤ) unit
    · have notUnit : ¬ n.Coprime (mark * inner) := fun both => innerUnit (both.of_dvd_right (dvd_mul_left inner mark))
      rw [MulChar.map_nonunit _ (mt (ZMod.isUnit_iff_coprime n (mark * inner)).mp notUnit),
        MulChar.map_nonunit _ (mt (ZMod.isUnit_iff_coprime n inner).mp innerUnit), mul_zero]
  · have notUnit : ¬ n.Coprime (mark * inner) := fun both => outerUnit (both.of_dvd_right (dvd_mul_right mark inner))
    rw [MulChar.map_nonunit _ (mt (ZMod.isUnit_iff_coprime n (mark * inner)).mp notUnit),
      MulChar.map_nonunit _ (mt (ZMod.isUnit_iff_coprime n mark).mp outerUnit), zero_mul]

def sprintChordMarkedCharacterColumn (N mark inner : ℕ) (bases : Finset ℕ) (χ : DirichletCharacter ℂ inner) : ℂ :=
  ∑ n ∈ ((range N).filter (fun n => n.Coprime N ∧ ∀ p ∈ bases, ¬p ∣ n)).filter
      (fun n => mark ∣ N - n),
    (ordinaryMangoldtWeight N n : ℂ) * (star (χ (N : ZMod inner)) * χ (n : ZMod inner))

/-- The actual marked input is the outer Fourier average with the inner
character retained at the product level. -/
theorem sprintChordMarkedCharacterColumn_projection {N mark inner : ℕ} [NeZero mark] [NeZero inner]
    (bases : Finset ℕ) (markUnit : N.Coprime mark) (χ : DirichletCharacter ℂ inner) :
    sprintChordMarkedCharacterColumn N mark inner bases χ * (mark.totient : ℂ) =
      ∑ ξ : DirichletCharacter ℂ mark, star (glue mark inner (ξ, χ) (N : ZMod (mark * inner))) *
        ordinaryPrunedCharacterSum N (mark * inner) bases (glue mark inner (ξ, χ)) := by
  unfold sprintChordMarkedCharacterColumn ordinaryPrunedCharacterSum
  rw [sum_filter, sum_mul]
  simp_rw [mul_sum, sprintChordGlue_apply_nat, star_mul]
  rw [sum_comm (s := (univ : Finset (DirichletCharacter ℂ mark)))]
  apply sum_congr rfl
  intro n member
  have below := (mem_range.mp (mem_filter.mp member).1).le
  have term :
      (∑ ξ : DirichletCharacter ℂ mark, (star (χ (N : ZMod inner)) * star (ξ (N : ZMod mark))) *
        ((ordinaryMangoldtWeight N n : ℂ) * (ξ (n : ZMod mark) * χ (n : ZMod inner)))) =
      ((ordinaryMangoldtWeight N n : ℂ) * (star (χ (N : ZMod inner)) * χ (n : ZMod inner))) *
        ∑ ξ : DirichletCharacter ℂ mark, star (ξ (N : ZMod mark)) * ξ (n : ZMod mark) := by
    rw [mul_sum]
    exact sum_congr rfl (fun _ _ => by ring)
  rw [term, ordinaryCharacterResidue markUnit below]
  by_cases hit : mark ∣ N - n <;> simp [hit]

private theorem sprintChordGlue_eq_one {mark inner : ℕ} [NeZero mark] [NeZero inner]
    (separate : mark.Coprime inner) (ξ : DirichletCharacter ℂ mark) (χ : DirichletCharacter ℂ inner) :
    glue mark inner (ξ, χ) = 1 ↔ ξ = 1 ∧ χ = 1 := by
  constructor
  · intro one
    have pair := (glue_bijective separate).injective (one.trans (map_one (glue mark inner)).symm)
    exact ⟨congrArg Prod.fst pair, congrArg Prod.snd pair⟩
  · rintro ⟨rfl, rfl⟩
    exact map_one (glue mark inner)

/-- In the marked average, the center is present exactly for the trivial
inner character and has the true reciprocal totient. -/
theorem sprintChordMarkedCharacterColumn_centered {N mark inner : ℕ} [NeZero mark] [NeZero inner]
    (bases : Finset ℕ) (separate : mark.Coprime inner) (markUnit : N.Coprime mark) (innerUnit : N.Coprime inner)
    (χ : DirichletCharacter ℂ inner) :
    sprintChordMarkedCharacterColumn N mark inner bases χ * (mark.totient : ℂ) -
        (if χ = 1 then (N : ℂ) / 6 else 0) =
      ∑ ξ : DirichletCharacter ℂ mark, star (glue mark inner (ξ, χ) (N : ZMod (mark * inner))) *
        (ordinaryPrunedCharacterSum N (mark * inner) bases (glue mark inner (ξ, χ)) -
          (if glue mark inner (ξ, χ) = 1 then (N : ℂ) / 6 else 0)) := by
  have productUnit := (ZMod.isUnit_iff_coprime N (mark * inner)).mpr (markUnit.mul_right innerUnit)
  have pole (ξ : DirichletCharacter ℂ mark) :
      star (glue mark inner (ξ, χ) (N : ZMod (mark * inner))) *
          (if glue mark inner (ξ, χ) = 1 then (N : ℂ) / 6 else 0) =
        (if ξ = 1 ∧ χ = 1 then (N : ℂ) / 6 else 0) := by
    by_cases principal : glue mark inner (ξ, χ) = 1
    · have components := (sprintChordGlue_eq_one separate ξ χ).mp principal
      simp only [principal, ite_true, ite_eq_left components, MulChar.one_apply productUnit, star_one, one_mul]
    · have components := mt (sprintChordGlue_eq_one separate ξ χ).mpr principal
      simp only [ite_eq_right principal, ite_eq_right components, mul_zero]
  have total :
      (∑ ξ : DirichletCharacter ℂ mark, star (glue mark inner (ξ, χ) (N : ZMod (mark * inner))) *
          (if glue mark inner (ξ, χ) = 1 then (N : ℂ) / 6 else 0)) =
        (if χ = 1 then (N : ℂ) / 6 else 0) := by
    simp_rw [pole]
    by_cases principal : χ = 1 <;> simp [principal]
  simp_rw [mul_sub, sum_sub_distrib, ← sprintChordMarkedCharacterColumn_projection bases markUnit, total]

set_option maxHeartbeats 2000000 in
/-- The genuine marked character average has the coefficient used by
the high ledger. The high mark is big enough to absorb the principal pole. -/
theorem sprintChordMarkedCharacterColumn_error_GRH [GeneralizedRiemannHypothesis] {N mark inner : ℕ}
    [NeZero mark] [NeZero inner]
    (left : (4283 / 100 : ℝ) ≤ log (N : ℝ)) (right : log (N : ℝ) ≤ 112)
    (level : log ((mark * inner : ℕ) : ℝ) ≤ 120) (markLog : 3 ≤ log (mark : ℝ))
    (bases : Finset ℕ) (basesPrime : ∀ p ∈ bases, p.Prime) (basesCount : bases.card ≤ 25001)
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
    have prior := ordinaryPrunedCharacterSum_bound (N := N)
      (by linarith only [left]) right level bases basesPrime basesCount character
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

#print axioms sprintChordMarkedCharacterColumn_error_GRH

end
end UnifiedSievePilot
