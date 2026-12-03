import OrdinaryTerminalSample
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

namespace UnifiedSievePilot

open Finset Real
open scoped Classical

noncomputable section

def terminalQuadraticCharacterColumn (N M : ℕ) (χ : DirichletCharacter ℂ M) : ℂ :=
  ∑ n ∈ (range N).filter (fun n => n.Coprime N),
    (ordinaryMangoldtWeight N n : ℂ) * χ (n : ZMod M)

theorem ordinaryCharacterResidue {N n M : ℕ} [NeZero M] (coprime : N.Coprime M)
    (below : n ≤ N) :
    (∑ χ : DirichletCharacter ℂ M, star (χ (N : ZMod M)) * χ (n : ZMod M)) =
      if M ∣ N-n then (M.totient : ℂ) else 0 := by
  have unit := (ZMod.isUnit_iff_coprime N M).mpr coprime
  have equivalent : ((N : ZMod M) = (n : ZMod M)) ↔ M ∣ N-n := by
    rw [eq_comm, ZMod.natCast_eq_natCast_iff, Nat.modEq_iff_dvd, ← Int.natCast_sub below]
    exact_mod_cast Iff.rfl
  have conjugate (χ : DirichletCharacter ℂ M) : star (χ (N : ZMod M)) = χ (N : ZMod M)⁻¹ := by
    rw [← MulChar.star_apply, MulChar.star_eq_inv, MulChar.inv_apply_eq_inv']
    have identity : χ (N : ZMod M) * χ (N : ZMod M)⁻¹ = 1 := by
      rw [← map_mul, ZMod.mul_inv_of_unit _ unit, map_one]
    exact inv_eq_of_mul_eq_one_right identity
  simp_rw [conjugate, DirichletCharacter.sum_char_inv_mul_char_eq ℂ unit, equivalent]

private theorem terminalRawProgression_weighted_projection {N M : ℕ} [NeZero M] (coprime : N.Coprime M) :
    (terminalRawProgression N M : ℂ) * (M.totient : ℂ) =
      ∑ χ : DirichletCharacter ℂ M, star (χ (N : ZMod M)) * terminalQuadraticCharacterColumn N M χ := by
  let inputs := (range N).filter (fun n => n.Coprime N)
  have support :
      (range N).filter (fun n => n.Coprime N ∧ M ∣ N-n) = inputs.filter (fun n => M ∣ N-n) := by
    ext n
    simp [inputs, and_assoc]
  unfold terminalRawProgression terminalQuadraticCharacterColumn
  rw [support, sum_filter]
  push_cast
  rw [sum_mul]
  simp_rw [mul_sum]
  rw [sum_comm (s := (univ : Finset (DirichletCharacter ℂ M)))]
  apply sum_congr rfl
  intro n member
  have below := (mem_range.mp (mem_filter.mp member).1).le
  have term : (∑ χ : DirichletCharacter ℂ M, star (χ (N : ZMod M)) *
      ((ordinaryMangoldtWeight N n : ℂ) * χ (n : ZMod M))) =
      (ordinaryMangoldtWeight N n : ℂ) *
        ∑ χ : DirichletCharacter ℂ M, star (χ (N : ZMod M)) * χ (n : ZMod M) := by
    rw [mul_sum]
    exact sum_congr rfl (fun _ _ => by ring)
  rw [term, ordinaryCharacterResidue coprime below]
  by_cases yes : M ∣ N-n <;> simp [yes]

/-- The actual reduced-residue error is bounded by the mean of the
same quadratic columns used elsewhere in the ordinary sieve. -/
theorem terminalRawProgression_error_le_character_mean {N M : ℕ} [NeZero M]
    (coprime : N.Coprime M) :
    |terminalRawProgression N M - ((N : ℝ) / 6) / (M.totient : ℝ)| ≤
      (∑ χ : DirichletCharacter ℂ M,
        ‖terminalQuadraticCharacterColumn N M χ - (if χ = 1 then (N : ℂ) / 6 else 0)‖) /
        (M.totient : ℝ) := by
  have unit := (ZMod.isUnit_iff_coprime N M).mpr coprime
  have pole : (∑ χ : DirichletCharacter ℂ M, star (χ (N : ZMod M)) *
      (if χ = 1 then (N : ℂ) / 6 else 0)) = (N : ℂ) / 6 := by
    simp [mul_ite, MulChar.one_apply unit]
  have centered :
      (terminalRawProgression N M : ℂ) * (M.totient : ℂ) - (N : ℂ) / 6 =
        ∑ χ : DirichletCharacter ℂ M, star (χ (N : ZMod M)) *
          (terminalQuadraticCharacterColumn N M χ - (if χ = 1 then (N : ℂ) / 6 else 0)) := by
    simp_rw [mul_sub, sum_sub_distrib, ← terminalRawProgression_weighted_projection coprime, pole]
  have normBound : ‖(terminalRawProgression N M : ℂ) * (M.totient : ℂ) - (N : ℂ) / 6‖ ≤
      ∑ χ : DirichletCharacter ℂ M,
        ‖terminalQuadraticCharacterColumn N M χ - (if χ = 1 then (N : ℂ) / 6 else 0)‖ := by
    rw [centered]
    apply (norm_sum_le _ _).trans
    apply sum_le_sum
    intro χ _
    rw [norm_mul, norm_star]
    exact mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)
  have positive : (0 : ℝ) < M.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos M))
  apply (le_div_iff₀ positive).mpr
  rw [show |terminalRawProgression N M - ((N : ℝ) / 6) / (M.totient : ℝ)| * (M.totient : ℝ) =
    |(terminalRawProgression N M - ((N : ℝ) / 6) / (M.totient : ℝ)) * (M.totient : ℝ)| by
      rw [abs_mul, abs_of_pos positive]]
  have combine :
      (terminalRawProgression N M - ((N : ℝ) / 6) / (M.totient : ℝ)) * (M.totient : ℝ) =
        terminalRawProgression N M * (M.totient : ℝ) - ((N : ℝ) / 6) := by field_simp
  rw [combine]
  simpa only [← Complex.ofReal_natCast, ← Complex.ofReal_mul, ← Complex.ofReal_sub, ← Complex.ofReal_div,
    ← Complex.ofReal_ofNat, Complex.norm_real, Real.norm_eq_abs] using normBound

theorem terminalRawProgression_error_le_of_columns {N M : ℕ} [NeZero M]
    (coprime : N.Coprime M) {error : ℝ}
    (bound : ∀ χ : DirichletCharacter ℂ M,
      ‖terminalQuadraticCharacterColumn N M χ - (if χ = 1 then (N : ℂ) / 6 else 0)‖ ≤ error) :
    |terminalRawProgression N M - ((N : ℝ) / 6) / (M.totient : ℝ)| ≤ error := by
  have total := sum_le_sum (s := (univ : Finset (DirichletCharacter ℂ M))) fun χ _ => bound χ
  simp only [sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card,
    DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity] at total
  have positive : (0 : ℝ) < M.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos M))
  exact (terminalRawProgression_error_le_character_mean coprime).trans
    ((div_le_iff₀ positive).mpr (total.trans_eq (by ring)))

private theorem squareModulus_log_le {modulus : ℕ} (positive : 0 < modulus)
    (bound : modulus ≤ 11400^2 * 1155) : log (modulus : ℝ) ≤ 27 := by
  have euler : (2.7 : ℝ) ≤ exp 1 := by linarith only [exp_one_gt_d9]
  have basePower : (2.7 : ℝ)^27 ≤ exp 27 := by
    have raise := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.7) euler 27
    rw [← exp_nat_mul] at raise
    simpa using raise
  apply (log_le_iff_le_exp (Nat.cast_pos.mpr positive)).mpr
  calc
    _ ≤ (11400 : ℝ)^2 * 1155 := by exact_mod_cast bound
    _ ≤ (2.7 : ℝ)^27 := by norm_num
    _ ≤ _ := basePower

/-- The small square columns use only the already-proved character mean
estimate at the restricted physical moduli, conditional on GRH. -/
theorem ordinaryPilotResidueError_of_quadraticColumns {N : ℕ}
    (left : (4643 / 100 : ℝ) ≤ log (N : ℝ)) (right : log (N : ℝ) ≤ 4667 / 100) (columns : ∀ (level : ℕ) [NeZero level],
      log (level : ℝ) ≤ 3 / 5 * log (N : ℝ) → ∀ χ : DirichletCharacter ℂ level,
        ‖terminalQuadraticCharacterColumn N level χ - (if χ = 1 then (N : ℂ) / 6 else 0)‖ ≤
          sqrt (N : ℝ) * ((50/193) * log (χ.conductor : ℝ) - 1/16 +
            (if χ = 1 then (3/5 : ℝ) else 0)) + (3 * (log (N : ℝ))^2 + 30 * log (N : ℝ) + 50)) :
    ordinaryPilotResidueError N := by
  intro modulus odd coprime bound
  have positive : 0 < modulus := by obtain ⟨d, equal⟩ := odd; omega
  letI : NeZero modulus := ⟨positive.ne'⟩
  have level := squareModulus_log_le positive bound
  have logNonnegative : 0 ≤ log (N : ℝ) := by linarith only [left]
  have NPositive : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at left)
  have NRPositive : (0 : ℝ) < N := Nat.cast_pos.mpr NPositive
  have lowRoot : (20000 : ℝ) ≤ sqrt (N : ℝ) := by
    have rootEq : sqrt (N : ℝ) = exp (log (N : ℝ) / 2) := by
      rw [← log_sqrt NRPositive.le, exp_log (sqrt_pos.mpr NRPositive)]
    have expBase : (2.7 : ℝ) ≤ exp 1 := by linarith only [exp_one_gt_d9]
    calc
      _ ≤ (2.7 : ℝ)^10 := by norm_num
      _ ≤ exp (1 : ℝ)^10 := pow_le_pow_left₀ (by norm_num) expBase 10
      _ ≤ _ := by
        rw [rootEq, ← exp_nat_mul]
        apply exp_le_exp.mpr
        linarith only [left]
  have square := pow_le_pow_left₀ logNonnegative right 2
  have remainder : 3 * (log (N : ℝ))^2 + 30 * log (N : ℝ) + 50 ≤
      (2 / 5 : ℝ) * sqrt (N : ℝ) := by linarith only [square, right, lowRoot]
  apply terminalRawProgression_error_le_of_columns coprime.symm
  intro χ
  have conductor : log (χ.conductor : ℝ) ≤ 27 :=
    (log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero χ.conductor_ne_zero))
      (by exact_mod_cast Nat.le_of_dvd positive χ.conductor_dvd_level)).trans level
  have pole : (if χ = 1 then (3 / 5 : ℝ) else 0) ≤ 3 / 5 := by split <;> norm_num
  have column := columns modulus (by linarith only [level, left]) χ
  have ratio := mul_le_mul_of_nonneg_left
    (show (50 / 193) * log (χ.conductor : ℝ) - 1 / 16 +
      (if χ = 1 then (3 / 5 : ℝ) else 0) ≤ (38 / 5 : ℝ) by linarith only [conductor, pole])
    (sqrt_nonneg (N : ℝ))
  linarith only [column, ratio, remainder]

#print axioms terminalRawProgression_error_le_of_columns
#print axioms ordinaryPilotResidueError_of_quadraticColumns

end
end UnifiedSievePilot
