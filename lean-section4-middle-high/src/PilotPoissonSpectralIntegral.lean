import PilotPoissonCauchy
import PilotPoissonMeasure
import PilotPoissonShortMoment

namespace UnifiedSievePilot

open Finset MeasureTheory Real
open ChenSections.SquarefreeCharacters ChenSections.PrimitiveCharacters

noncomputable section

/-- The normalized number of primitive characters is the multiplicative density. -/
theorem pilotPoissonPrimitiveFamilyDensity {f : ℕ} (squarefree : Squarefree f) :
    ((primitiveFamily f).card : ℝ) / (f.totient : ℝ) = ChenSections.SharedWindows.density f := by
  classical
  have coprimeOne : IsCoprime (1 : ℤ) (f : ℤ) := ⟨1, 0, by ring⟩
  have atOne := squarefreePrimitiveProjector squarefree 1 1 coprimeOne coprimeOne
  have product :
      (∏ p ∈ f.primeFactors, (1 - 1 / ((p : ℂ) - 1))) =
        (ChenSections.SharedWindows.density f : ℂ) := by
    unfold ChenSections.SharedWindows.density
    push_cast
    apply Finset.prod_congr rfl
    intro p member
    have pGreater : 1 < p := (Nat.prime_of_mem_primeFactors member).one_lt
    have divisor : (p : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (ne_of_gt pGreater))
    field_simp [divisor]
    <;> ring
  simp only [sub_self, dvd_zero, ite_true] at atOne
  rw [product] at atOne
  apply_fun Complex.re at atOne
  simpa [primitiveInner, ← Complex.ofReal_natCast, ← Complex.ofReal_div] using atOne

/-- The short spacing correction factors into the primitive character density
and the prime-local product used by the conductor boxes. -/
theorem pilotPoissonCorrection_eq {f : ℕ} (squarefree : Squarefree f) (odd : Odd f) :
    ChenSections.SharedWindows.correction f =
      ChenSections.SharedWindows.density f *
        ∏ p ∈ f.primeFactors, (2 * (p : ℝ) - 3) / ((p : ℝ) * ((p : ℝ) - 2)) := by
  rw [ChenSections.SharedWindows.correction_product squarefree,
    ChenSections.SharedWindows.density, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p member
  have prime := Nat.prime_of_mem_primeFactors member
  have oddPrime := odd.of_dvd_nat (Nat.dvd_of_mem_primeFactors member)
  have largeNat : 3 ≤ p := by
    have := prime.two_le
    obtain ⟨k, equation⟩ := oddPrime
    omega
  have large : (3 : ℝ) ≤ p := by exact_mod_cast largeNat
  field_simp [show (p : ℝ) ≠ 0 by linarith, show (p : ℝ) - 1 ≠ 0 by linarith,
    show (p : ℝ) - 2 ≠ 0 by linarith]

/-- The actual short Mellin column and the long-column fourth moments give
the normalized single-conductor bound used before the finite spectral sum. -/
theorem pilotPoissonPrimitiveDominatedIntegral_le {f : ℕ} [NeZero f]
    (squarefree : Squarefree f) (odd : Odd f)
    (points : Finset ℕ) (amplitude : ℕ → ℝ)
    (long : DirichletCharacter ℂ f → ℝ → ℝ)
    {denominator : ℝ → ℝ} (denominatorMeasurable : Measurable denominator)
    (denominatorNonneg : ∀ y, 0 ≤ denominator y)
    (denominatorBound : ∀ y, denominator y ≤ pilotPoissonFourthDensity y)
    {harmonicCap pairCap fourthPrice : ℝ}
    (support : ∀ p ∈ points, 0 < p)
    (amplitudeBound : ∀ p ∈ points, |amplitude p| ≤ 1)
    (harmonic : (∑ p ∈ points, 1 / (p : ℝ)) ≤ harmonicCap)
    (spacing : ∀ m : ℕ, Odd m →
      ChenSections.SharedWindows.offDiagonal points ∅ m (fun p => 1 / sqrt (p : ℝ)) ≤ pairCap / m)
    (longMeasurable : ∀ χ ∈ primitiveFamily f, Measurable (long χ))
    (longBound : ∀ χ ∈ primitiveFamily f,
      Integrable (fun y => pilotPoissonFourthDensity y * long χ y ^ 4) ∧
      (∫ y : ℝ, pilotPoissonFourthDensity y * long χ y ^ 4) ≤
        ((1 + 4 / sqrt 3) / 13) * fourthPrice) :
    (∑ χ ∈ primitiveFamily f, ∫ y : ℝ,
      denominator y *
        ‖pilotPoissonShortColumn χ points amplitude y‖ * long χ y ^ 2) / (f.totient : ℝ) ≤
      ((1 + 4 / sqrt 3) / 13) * ChenSections.SharedWindows.density f *
        sqrt ((harmonicCap + pairCap *
          ∏ p ∈ f.primeFactors, (2 * (p : ℝ) - 3) / ((p : ℝ) * ((p : ℝ) - 2))) * fourthPrice) := by
  let short (χ : DirichletCharacter ℂ f) (y : ℝ) := ‖pilotPoissonShortColumn χ points amplitude y‖
  have shortMeasurable (χ : DirichletCharacter ℂ f) : Measurable (short χ) := by
    unfold short pilotPoissonShortColumn
    fun_prop
  obtain ⟨shortIntegrable, shortBound⟩ := pilotPoissonShortMoment_le squarefree odd points amplitude
    amplitudeBound support harmonic spacing pilotPoissonFourthDensity_measurable
    pilotPoissonFourthDensity_nonneg pilotPoissonFourthDensity_integrable
  rw [pilotPoissonFourthDensity_integral] at shortBound
  have bound := pilotPoissonFamilyIntegral_le (primitiveFamily f) (fun _ => 1 / (f.totient : ℝ))
    short long denominatorMeasurable pilotPoissonFourthDensity_measurable
    denominatorNonneg denominatorBound (fun _ _ => by positivity)
    (fun χ _ => shortMeasurable χ) longMeasurable (fun _ _ _ => norm_nonneg _)
    shortIntegrable (fun χ member => (longBound χ member).1)
  simp_rw [show ∀ x : ℝ, 1 / (f.totient : ℝ) * x = x / (f.totient : ℝ) by intro x; ring,
    ← Finset.sum_div] at bound
  calc
    _ ≤ sqrt (((1 + 4 / sqrt 3) / 13 *
          (harmonicCap * ChenSections.SharedWindows.density f +
            pairCap * ChenSections.SharedWindows.correction f)) *
        ((1 + 4 / sqrt 3) / 13 * ChenSections.SharedWindows.density f * fourthPrice)) := by
      apply bound.trans
      apply Real.sqrt_le_sqrt
      have fourth :
          (∑ χ ∈ primitiveFamily f, ∫ y : ℝ, pilotPoissonFourthDensity y * long χ y ^ 4) /
            (f.totient : ℝ) ≤ ((1 + 4 / sqrt 3) / 13) * ChenSections.SharedWindows.density f *
              fourthPrice := by
        calc
          _ ≤ (∑ _χ ∈ primitiveFamily f, ((1 + 4 / sqrt 3) / 13) * fourthPrice) /
              (f.totient : ℝ) :=
            div_le_div_of_nonneg_right (Finset.sum_le_sum fun χ member => (longBound χ member).2)
              (Nat.cast_nonneg _)
          _ = _ := by
            rw [Finset.sum_const, nsmul_eq_mul, ← pilotPoissonPrimitiveFamilyDensity squarefree]
            ring
      have sumShortNonneg :
          0 ≤ (∑ χ ∈ primitiveFamily f, ∫ y : ℝ, pilotPoissonFourthDensity y * short χ y ^ 2) /
            (f.totient : ℝ) :=
        div_nonneg (Finset.sum_nonneg fun χ _ => integral_nonneg fun y =>
          mul_nonneg (pilotPoissonFourthDensity_nonneg y) (sq_nonneg _)) (Nat.cast_nonneg _)
      have sumLongNonneg :
          0 ≤ (∑ χ ∈ primitiveFamily f, ∫ y : ℝ, pilotPoissonFourthDensity y * long χ y ^ 4) /
            (f.totient : ℝ) :=
        div_nonneg (Finset.sum_nonneg fun χ _ => integral_nonneg fun y =>
          mul_nonneg (pilotPoissonFourthDensity_nonneg y) (by positivity)) (Nat.cast_nonneg _)
      exact mul_le_mul shortBound fourth sumLongNonneg (sumShortNonneg.trans shortBound)
    _ = _ := by
      rw [pilotPoissonCorrection_eq squarefree odd]
      have scalingNonneg : 0 ≤ ((1 + 4 / sqrt (3 : ℝ)) / 13) * ChenSections.SharedWindows.density f := by
        rw [← pilotPoissonPrimitiveFamilyDensity squarefree]
        positivity
      rw [show ((1 + 4 / sqrt (3 : ℝ)) / 13 *
        (harmonicCap * ChenSections.SharedWindows.density f + pairCap *
          (ChenSections.SharedWindows.density f * ∏ p ∈ f.primeFactors,
            (2 * (p : ℝ) - 3) / ((p : ℝ) * ((p : ℝ) - 2))))) *
        ((1 + 4 / sqrt 3) / 13 * ChenSections.SharedWindows.density f * fourthPrice) =
        (((1 + 4 / sqrt 3) / 13) * ChenSections.SharedWindows.density f) ^ 2 *
          ((harmonicCap + pairCap * ∏ p ∈ f.primeFactors,
            (2 * (p : ℝ) - 3) / ((p : ℝ) * ((p : ℝ) - 2))) * fourthPrice) by ring]
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq scalingNonneg]

/-- The actual short Mellin column and the long-column fourth moments give
the normalized single-conductor bound used before the finite spectral sum. -/
theorem pilotPoissonPrimitiveIntegral_le {f : ℕ} [NeZero f]
    (squarefree : Squarefree f) (odd : Odd f)
    (points : Finset ℕ) (amplitude : ℕ → ℝ)
    (long : DirichletCharacter ℂ f → ℝ → ℝ)
    {harmonicCap pairCap fourthPrice : ℝ}
    (support : ∀ p ∈ points, 0 < p)
    (amplitudeBound : ∀ p ∈ points, |amplitude p| ≤ 1)
    (harmonic : (∑ p ∈ points, 1 / (p : ℝ)) ≤ harmonicCap)
    (spacing : ∀ m : ℕ, Odd m →
      ChenSections.SharedWindows.offDiagonal points ∅ m (fun p => 1 / sqrt (p : ℝ)) ≤ pairCap / m)
    (longMeasurable : ∀ χ ∈ primitiveFamily f, Measurable (long χ))
    (longBound : ∀ χ ∈ primitiveFamily f,
      Integrable (fun y => pilotPoissonFourthDensity y * long χ y ^ 4) ∧
      (∫ y : ℝ, pilotPoissonFourthDensity y * long χ y ^ 4) ≤
        ((1 + 4 / sqrt 3) / 13) * fourthPrice) :
    (∑ χ ∈ primitiveFamily f, ∫ y : ℝ,
      (1 / (2 * π * sqrt ((y ^ 2 + 9 / 4) * (y ^ 2 + 25 / 4)))) *
        ‖pilotPoissonShortColumn χ points amplitude y‖ * long χ y ^ 2) / (f.totient : ℝ) ≤
      ((1 + 4 / sqrt 3) / 13) * ChenSections.SharedWindows.density f *
        sqrt ((harmonicCap + pairCap *
          ∏ p ∈ f.primeFactors, (2 * (p : ℝ) - 3) / ((p : ℝ) * ((p : ℝ) - 2))) * fourthPrice) := by
  exact pilotPoissonPrimitiveDominatedIntegral_le squarefree odd points amplitude long
    (by fun_prop) (fun _ => by positivity) pilotPoissonMellinBaseDensity_le
    support amplitudeBound harmonic spacing longMeasurable longBound
#print axioms pilotPoissonPrimitiveDominatedIntegral_le
#print axioms pilotPoissonPrimitiveIntegral_le

end

end UnifiedSievePilot
