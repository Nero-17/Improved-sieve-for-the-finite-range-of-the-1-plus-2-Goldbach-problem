import SprintOrdinaryAPCharacter
import SprintTailDistributionGRH

namespace UnifiedSievePilot

open ChenSections ChenSections.SectionFourProgression Finset Real
open scoped Classical

noncomputable section

/-- At the beginning of the central range the negative primitive coefficient
already pays the complete finite pruning remainder for the specified bases. -/
theorem ordinary_actual_quadratic_distribution_of_log_ge_90 [GeneralizedRiemannHypothesis]
    {N modulus : ℕ} [NeZero modulus] (character : DirichletCharacter ℂ modulus) (bases : Finset ℕ)
    (primeBases : ∀ p ∈ bases, p.Prime) (basesCount : bases.card ≤ 25001)
    (lengthLower : 90 ≤ log (N : ℝ)) (level : log (modulus : ℝ) ≤ 3 / 5 * log (N : ℝ)) :
    ‖prunedQuadraticColumn N modulus bases character - (if character = 1 then (N : ℂ) / 6 else 0)‖ ≤
      sqrt N * ((50 / 193) * log (character.conductor : ℝ) +
        (if character = 1 then 3 / 5 else 0)) := by
  let length := log (N : ℝ)
  have lengthPositive : 0 < length := by linarith only [lengthLower]
  have numberPositive : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by
    rintro rfl
    norm_num at lengthLower))
  have squareRootEquality : sqrt (N : ℝ) = exp (length / 2) := by
    rw [← log_sqrt numberPositive.le, exp_log (sqrt_pos.mpr numberPositive)]
  have series := sum_le_exp_of_nonneg (show 0 ≤ length / 2 by positivity) 7
  norm_num [sum_range_succ, Nat.factorial] at series
  have sixthTerm : length ^ 6 / 46080 ≤ exp (length / 2) := by
    nlinarith only [series, lengthPositive.le, sq_nonneg length, pow_nonneg lengthPositive.le 3,
      pow_nonneg lengthPositive.le 4, pow_nonneg lengthPositive.le 5]
  have fifthPower : 90 ^ 5 ≤ length ^ 5 :=
    pow_le_pow_left₀ (by norm_num) lengthLower 5
  have fourthPower : 90 ^ 4 ≤ length ^ 4 :=
    pow_le_pow_left₀ (by norm_num) lengthLower 4
  have lengthSixth : (90 : ℝ) ^ 5 * length ≤ length ^ 6 := by
    nlinarith only [mul_le_mul_of_nonneg_right fifthPower lengthPositive.le]
  have fourthToSquare : (90 : ℝ) ^ 4 * length ^ 2 ≤ length ^ 6 := by
    nlinarith only [mul_le_mul_of_nonneg_right fourthPower (sq_nonneg length)]
  have rootLinear : (8000 : ℝ) * length ≤ sqrt (N : ℝ) / 16 := by
    rw [squareRootEquality]
    nlinarith only [lengthSixth, sixthTerm, lengthPositive.le]
  have rootSquare : 5 * length ^ 2 ≤ sqrt (N : ℝ) / 16 := by
    rw [squareRootEquality]
    nlinarith only [fourthToSquare, sixthTerm, sq_nonneg length]
  have count : (bases.card : ℝ) ≤ 25001 := by exact_mod_cast basesCount
  have pruning : 2 + (4 / 5 : ℝ) * length ^ 2 + (bases.card : ℝ) * length / 4 ≤ sqrt (N : ℝ) / 16 := by
    have linear := mul_le_mul_of_nonneg_right count lengthPositive.le
    have combined := add_le_add (mul_le_mul_of_nonneg_left rootLinear (by norm_num : (0 : ℝ) ≤ 4 / 5))
      (mul_le_mul_of_nonneg_left rootSquare (by norm_num : (0 : ℝ) ≤ 1 / 5))
    have elementary : 2 + (4 / 5 : ℝ) * length ^ 2 + (25001 : ℝ) * length / 4 ≤
        (4 / 5 : ℝ) * (8000 * length) + (1 / 5 : ℝ) * (5 * length ^ 2) := by
      nlinarith only [lengthLower, sq_nonneg length]
    linarith only [linear, combined, elementary]
  have primitive := ordinary_actual_quadratic_distribution_with_pruning character bases primeBases
    (show 42.83 ≤ length by linarith only [lengthLower]) level
  change _ ≤ sqrt (N : ℝ) * _ + 2 + (4 / 5 : ℝ) * length ^ 2 + (bases.card : ℝ) * length / 4 at primitive
  nlinarith only [primitive, pruning]

/-- An actual unit-residue AP error under GRH. The pole contributes just
one term in the mean, so its price is divided by the totient. -/
theorem ordinaryPrunedAPError_le_log_of_GRH [GeneralizedRiemannHypothesis]
    {N modulus : ℕ} [NeZero modulus] (bases : Finset ℕ)
    (primeBases : ∀ p ∈ bases, p.Prime) (basesCount : bases.card ≤ 25001)
    (lengthLower : 90 ≤ log (N : ℝ)) (level : log (modulus : ℝ) ≤ 3 / 5 * log (N : ℝ))
    (coprime : N.Coprime modulus) :
    |ordinaryPrunedAPError N modulus bases| ≤
      sqrt N * ((50 / 193) * log (modulus : ℝ) + (3 / 5) / (modulus.totient : ℝ)) := by
  have positive : (0 : ℝ) < modulus.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos modulus))
  apply (ordinaryPrunedAPError_le_character_mean coprime bases).trans
  apply (div_le_iff₀ positive).mpr
  have every (χ : DirichletCharacter ℂ modulus) :
      ‖prunedQuadraticColumn N modulus bases χ - (if χ = 1 then (N : ℂ) / 6 else 0)‖ ≤
        sqrt N * ((50 / 193) * log (modulus : ℝ) + (if χ = 1 then 3 / 5 else 0)) := by
    have conductor := log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero χ.conductor_ne_zero))
      (show (χ.conductor : ℝ) ≤ modulus by
        exact_mod_cast Nat.le_of_dvd (NeZero.pos modulus) χ.conductor_dvd_level)
    refine (ordinary_actual_quadratic_distribution_of_log_ge_90 χ bases primeBases basesCount lengthLower level).trans ?_
    gcongr
  refine (sum_le_sum (s := (univ : Finset (DirichletCharacter ℂ modulus))) fun χ _ => every χ).trans_eq ?_
  rw [← mul_sum, sum_add_distrib]
  simp only [sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card,
    DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity, sum_ite_eq', mem_univ, ite_true]
  field_simp [positive.ne']
  <;> ring

#print axioms ordinary_actual_quadratic_distribution_of_log_ge_90
#print axioms ordinaryPrunedAPError_le_log_of_GRH

end

end UnifiedSievePilot
