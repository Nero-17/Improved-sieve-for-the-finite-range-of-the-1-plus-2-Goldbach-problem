import SprintOrdinaryAPHead
import OrdinaryTerminalFourier
import SprintLowOrdinaryProgression

namespace UnifiedSievePilot

open Finset Real ChenSections.SectionFourProgression
open scoped Classical

noncomputable section

private theorem ordinaryPrunedRawAP_weighted_projection {N modulus : ℕ} [NeZero modulus]
    (coprime : N.Coprime modulus) (bases : Finset ℕ) :
    (ordinaryPrunedRawAP N modulus bases : ℂ) * (modulus.totient : ℂ) =
      ∑ χ : DirichletCharacter ℂ modulus,
        star (χ (N : ZMod modulus)) * ordinaryPrunedCharacterSum N modulus bases χ := by
  unfold ordinaryPrunedRawAP ordinaryPrunedCharacterSum
  rw [sum_filter]
  push_cast
  rw [sum_mul]
  simp_rw [mul_sum]
  rw [sum_comm (s := (univ : Finset (DirichletCharacter ℂ modulus)))]
  apply sum_congr rfl
  intro n member
  have below := (mem_range.mp (mem_filter.mp member).1).le
  have term : (∑ χ : DirichletCharacter ℂ modulus, star (χ (N : ZMod modulus)) *
      ((ordinaryMangoldtWeight N n : ℂ) * χ (n : ZMod modulus))) =
      (ordinaryMangoldtWeight N n : ℂ) *
        ∑ χ : DirichletCharacter ℂ modulus, star (χ (N : ZMod modulus)) * χ (n : ZMod modulus) := by
    rw [mul_sum]
    exact sum_congr rfl (fun _ _ => by ring)
  rw [term, ordinaryCharacterResidue coprime below]
  by_cases yes : modulus ∣ N - n <;> simp [yes]

/-- The signed error uses exactly the centered pruned quadratic character
columns and the unit residue phase. -/
theorem ordinaryPrunedAPError_eq_character {N modulus : ℕ} [NeZero modulus]
    (coprime : N.Coprime modulus) (bases : Finset ℕ) :
    (ordinaryPrunedAPError N modulus bases : ℂ) * (modulus.totient : ℂ) =
      ∑ χ : DirichletCharacter ℂ modulus, star (χ (N : ZMod modulus)) *
        (prunedQuadraticColumn N modulus bases χ - (if χ = 1 then (N : ℂ) / 6 else 0)) := by
  have unit := (ZMod.isUnit_iff_coprime N modulus).mpr coprime
  have pole : (∑ χ : DirichletCharacter ℂ modulus, star (χ (N : ZMod modulus)) *
      (if χ = 1 then (N : ℂ) / 6 else 0)) = (N : ℂ) / 6 := by
    simp [mul_ite, MulChar.one_apply unit]
  have modulusPositive := Nat.totient_pos.mpr (NeZero.pos modulus)
  have totientNonzero : (modulus.totient : ℂ) ≠ 0 := by exact_mod_cast modulusPositive.ne'
  have centered :
      (ordinaryPrunedRawAP N modulus bases : ℂ) * (modulus.totient : ℂ) - (N : ℂ) / 6 =
        ∑ χ : DirichletCharacter ℂ modulus, star (χ (N : ZMod modulus)) *
          (ordinaryPrunedCharacterSum N modulus bases χ - (if χ = 1 then (N : ℂ) / 6 else 0)) := by
    simp_rw [mul_sub, sum_sub_distrib, ← ordinaryPrunedRawAP_weighted_projection coprime, pole]
  simp_rw [← ordinaryPrunedCharacterSum_eq]
  rw [← centered]
  unfold ordinaryPrunedAPError ordinaryAPPrincipal
  rw [if_pos coprime]
  push_cast
  field_simp

/-- The true AP error is bounded by the normalized centered column norms.
The primality and size constraints on the deleted bases enter only when a
bound for each individual character column is applied. -/
theorem ordinaryPrunedAPError_le_character_mean {N modulus : ℕ} [NeZero modulus]
    (coprime : N.Coprime modulus) (bases : Finset ℕ) :
    |ordinaryPrunedAPError N modulus bases| ≤
      (∑ χ : DirichletCharacter ℂ modulus,
        ‖prunedQuadraticColumn N modulus bases χ - (if χ = 1 then (N : ℂ) / 6 else 0)‖) /
        (modulus.totient : ℝ) := by
  have bound : ‖(ordinaryPrunedAPError N modulus bases : ℂ) * (modulus.totient : ℂ)‖ ≤
      ∑ χ : DirichletCharacter ℂ modulus,
        ‖prunedQuadraticColumn N modulus bases χ - (if χ = 1 then (N : ℂ) / 6 else 0)‖ := by
    rw [ordinaryPrunedAPError_eq_character coprime]
    apply (norm_sum_le _ _).trans
    apply sum_le_sum
    intro χ _
    rw [norm_mul, norm_star]
    exact mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)
  apply (le_div_iff₀ (Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos modulus)))).mpr
  simpa only [← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_mul, abs_of_nonneg (Nat.cast_nonneg modulus.totient : (0 : ℝ) ≤ modulus.totient)] using bound

#print axioms ordinaryPrunedAPError_eq_character
#print axioms ordinaryPrunedAPError_le_character_mean

end

end UnifiedSievePilot
