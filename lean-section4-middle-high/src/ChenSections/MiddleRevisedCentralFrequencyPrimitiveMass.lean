import ChenSections.MiddleRevisedCentralSelberg
import ChenSections.SquarefreeCharacters

namespace ChenSections.MiddleRevised

open Finset PrimitiveCharacters SquarefreeCharacters

noncomputable section

private theorem primitive_card_prime_product (primes : Finset ℕ)
    (prime : ∀ p ∈ primes, p.Prime) :
    ((primitiveFamily (∏ p ∈ primes, p)).card : ℝ) = ∏ p ∈ primes, ((p : ℝ) - 2) := by
  classical
  induction primes using Finset.induction_on with
  | empty =>
    have oneFamily : primitiveFamily 1 = {1} := by
      have membership (χ : DirichletCharacter ℂ 1) : χ ∈ primitiveFamily 1 ↔ χ.IsPrimitive := by
        simp only [primitiveFamily, mem_filter, mem_univ, true_and]
      ext χ
      rw [membership, DirichletCharacter.level_one χ]
      exact iff_of_true DirichletCharacter.isPrimitive_one_level_one (mem_singleton_self 1)
    rw [congrArg (fun n => ((primitiveFamily n).card : ℝ))
      (prod_empty : (∏ p ∈ (∅ : Finset ℕ), p) = 1), oneFamily]
    simp
  | @insert p primes outside inductionHypothesis =>
    have head := prime p (mem_insert_self _ _)
    have tail (q : ℕ) (member : q ∈ primes) := prime q (mem_insert_of_mem member)
    let : Fact p.Prime := ⟨head⟩
    let : NeZero p := ⟨head.ne_zero⟩
    let : NeZero (∏ q ∈ primes, q) := ⟨prod_ne_zero_iff.mpr fun q member => (tail q member).ne_zero⟩
    have coprime : p.Coprime (∏ q ∈ primes, q) := Nat.coprime_prod_right_iff.mpr fun q member =>
      (Nat.coprime_primes head (tail q member)).mpr fun equal => outside (equal ▸ member)
    rw [congrArg (fun n => ((primitiveFamily n).card : ℝ))
      (prod_insert outside : (∏ q ∈ insert p primes, q) = p * ∏ q ∈ primes, q), prod_insert outside]
    rw [← primitiveFamily_image coprime, card_image_of_injective _ (glue_bijective coprime).injective,
      card_product, Nat.cast_mul, primitiveFamily_card, Nat.cast_sub head.two_le,
      inductionHypothesis tail]
    norm_num

theorem commonFrequency_primitive_card_squarefree {n : ℕ} (squarefree : Squarefree n) :
    ((primitiveFamily n).card : ℝ) = ∏ p ∈ n.primeFactors, ((p : ℝ) - 2) := by
  have product := primitive_card_prime_product n.primeFactors (fun _ => Nat.prime_of_mem_primeFactors)
  rw [congrArg (fun n => ((primitiveFamily n).card : ℝ)) (Nat.prod_primeFactors_of_squarefree squarefree)] at product
  exact product

private theorem prime_factor_three_le {n p : ℕ} (coprime : n.Coprime 210) (member : p ∈ n.primeFactors) :
    (3 : ℝ) ≤ p := by
  have prime := Nat.prime_of_mem_primeFactors member
  have two := prime.two_le
  have pCoprime := coprime.of_dvd_left (Nat.dvd_of_mem_primeFactors member)
  have notTwo : p ≠ 2 := fun equal => (by decide : ¬Nat.Coprime 2 210) (equal ▸ pCoprime)
  exact_mod_cast (show 3 ≤ p by omega)

/-- The Selberg factors cancel the number of true primitive characters. -/
theorem commonFrequency_primitiveMass_eq_one {n : ℕ} (squarefree : Squarefree n) (coprime : n.Coprime 210) :
    upperSwitchSelbergWeight n * ((primitiveFamily n).card : ℝ) = 1 := by
  rw [commonFrequency_primitive_card_squarefree squarefree, upperSwitchSelbergWeight, ← prod_mul_distrib]
  exact prod_eq_one fun p member => div_mul_cancel₀ 1 (by linarith only [prime_factor_three_le coprime member])

/-- The absolute Selberg coefficient of a fixed primitive character on `j*u*v`,
after extracting the common-principal normalization. -/
def commonFrequencyLowPrimitiveCoefficient (r j u v : ℕ) : ℝ :=
  upperSwitchSelbergWeight r *
    (upperSwitchSelbergWeight (j * u * v) * ∏ p ∈ j.primeFactors, (1 - 1 / ((p : ℝ) - 2)))

theorem commonFrequency_sharedPrimitiveFactor_bounds {j : ℕ} (coprime : j.Coprime 210) :
    0 ≤ (∏ p ∈ j.primeFactors, (1 - 1 / ((p : ℝ) - 2))) ∧
      (∏ p ∈ j.primeFactors, (1 - 1 / ((p : ℝ) - 2))) ≤ 1 := by
  have localNonnegative (p : ℕ) (member : p ∈ j.primeFactors) : 0 ≤ 1 - 1 / ((p : ℝ) - 2) := by
    have lower := prime_factor_three_le coprime member
    exact sub_nonneg.mpr ((div_le_one (by linarith)).mpr (by linarith))
  refine ⟨prod_nonneg localNonnegative, ?_⟩
  calc
    _ ≤ ∏ _p ∈ j.primeFactors, (1 : ℝ) := prod_le_prod₀ localNonnegative fun p member =>
      sub_le_self 1 (div_nonneg (by norm_num) (by linarith only [prime_factor_three_le coprime member]))
    _ = _ := by simp

theorem commonFrequency_lowPrimitiveCoefficient_nonneg {r j u v : ℕ}
    (coprime : (j * u * v).Coprime 210) : 0 ≤ commonFrequencyLowPrimitiveCoefficient r j u v := by
  have jCoprime := coprime.of_dvd_left ((dvd_mul_right j u).trans (dvd_mul_right (j * u) v))
  exact mul_nonneg (upperSwitchSelbergWeight_nonneg r)
    (mul_nonneg (upperSwitchSelbergWeight_nonneg _) (commonFrequency_sharedPrimitiveFactor_bounds jCoprime).1)

theorem commonFrequency_lowPrimitiveMass_le {r j u v : ℕ} (squarefree : Squarefree (j * u * v))
    (coprime : (j * u * v).Coprime 210) :
    commonFrequencyLowPrimitiveCoefficient r j u v * ((primitiveFamily (j * u * v)).card : ℝ) ≤
      upperSwitchSelbergWeight r := by
  have jCoprime := coprime.of_dvd_left ((dvd_mul_right j u).trans (dvd_mul_right (j * u) v))
  unfold commonFrequencyLowPrimitiveCoefficient
  calc
    _ = upperSwitchSelbergWeight r * ((upperSwitchSelbergWeight (j * u * v) *
        ((primitiveFamily (j * u * v)).card : ℝ)) * ∏ p ∈ j.primeFactors, (1 - 1 / ((p : ℝ) - 2))) := by ring
    _ ≤ _ := by
      rw [commonFrequency_primitiveMass_eq_one squarefree coprime, one_mul]
      exact mul_le_of_le_one_right (upperSwitchSelbergWeight_nonneg r) (commonFrequency_sharedPrimitiveFactor_bounds jCoprime).2

/-- A complete head-character average and the true primitive tail sum cost at
most the common-principal weight times the uniform prime-column bound. -/
theorem commonFrequency_low_primitiveColumn_le {D r j u v : ℕ} [NeZero D] {bound : ℝ}
    (squarefree : Squarefree (j * u * v)) (coprime : (j * u * v).Coprime 210) (boundNonnegative : 0 ≤ bound)
    (column : DirichletCharacter ℂ D → DirichletCharacter ℂ (j * u * v) → ℝ)
    (columnUpper : ∀ ξ, ∀ χ ∈ primitiveFamily (j * u * v), column ξ χ ≤ bound) :
    commonFrequencyLowPrimitiveCoefficient r j u v *
      ((∑ ξ : DirichletCharacter ℂ D, ∑ χ ∈ primitiveFamily (j * u * v), column ξ χ) / (D.totient : ℝ)) ≤
      upperSwitchSelbergWeight r * bound := by
  classical
  have totientPositive : (0 : ℝ) < D.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos D))
  have average : (∑ ξ : DirichletCharacter ℂ D, ∑ χ ∈ primitiveFamily (j * u * v), column ξ χ) /
      (D.totient : ℝ) ≤ ((primitiveFamily (j * u * v)).card : ℝ) * bound := by
    calc
      _ ≤ (∑ _ξ : DirichletCharacter ℂ D, ∑ _χ ∈ primitiveFamily (j * u * v), bound) / (D.totient : ℝ) :=
        div_le_div_of_nonneg_right (sum_le_sum fun ξ _ => sum_le_sum (columnUpper ξ)) totientPositive.le
      _ = _ := by
        simp only [sum_const, nsmul_eq_mul, card_univ, ← Nat.card_eq_fintype_card,
          DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
        field_simp [totientPositive.ne']
  calc
    _ ≤ commonFrequencyLowPrimitiveCoefficient r j u v * (((primitiveFamily (j * u * v)).card : ℝ) * bound) :=
      mul_le_mul_of_nonneg_left average (commonFrequency_lowPrimitiveCoefficient_nonneg coprime)
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (commonFrequency_lowPrimitiveMass_le squarefree coprime) boundNonnegative

#print axioms commonFrequency_primitiveMass_eq_one
#print axioms commonFrequency_low_primitiveColumn_le

end

end ChenSections.MiddleRevised
