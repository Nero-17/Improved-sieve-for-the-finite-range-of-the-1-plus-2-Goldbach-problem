import PilotPoissonSpectralIntegral
import ChenSections.SectionFourQuadraticCharacter

namespace UnifiedSievePilot

open Finset MeasureTheory Real
open ChenSections.PrimitiveCharacters ChenSections.Section4Windows
open ChenSections.SectionFour.QuadraticMellin ChenSections.LowerSwitchedProofMellin

noncomputable section

private theorem quadraticMellinAbs_eq (y : ℝ) :
    ChenSections.SharedMoments.mellinAbs y =
      1 / sqrt ((y ^ 2 + 9 / 4) * (y ^ 2 + 25 / 4)) := by
  unfold ChenSections.SharedMoments.mellinAbs
  rw [norm_div, norm_one]
  congr 1
  rw [← Real.sqrt_sq (norm_nonneg _)]
  congr 1
  rw [norm_mul, mul_pow, Complex.sq_norm, Complex.sq_norm]
  norm_num [Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
  ring

/-- For the physical quadratic weight and two identical long hats, the finite
primitive-character triple is bounded by the Poisson conductor price. -/
theorem pilotPoissonPrimitiveTriple_le {f N : ℕ} [NeZero f]
    (squarefree : Squarefree f) (odd : Odd f) (NPositive : 0 < N)
    {length : ℝ} (lengthLower : 43 ≤ length)
    (shortPoints longPoints : Finset ℕ) (shortWeight longWeight : ℝ → ℝ)
    (shortPositive : ∀ p ∈ shortPoints, 0 < p) (longPositive : ∀ p ∈ longPoints, 0 < p)
    (shortWeightBound : ∀ p ∈ shortPoints, |shortWeight (log (p : ℝ))| ≤ 1)
    {harmonicCap pairCap fourthPrice : ℝ}
    (harmonic : (∑ p ∈ shortPoints, 1 / (p : ℝ)) ≤ harmonicCap)
    (spacing : ∀ m : ℕ, Odd m →
      ChenSections.SharedWindows.offDiagonal shortPoints ∅ m (fun p => 1 / sqrt (p : ℝ)) ≤ pairCap / m)
    (longBound : ∀ χ ∈ primitiveFamily f,
      Integrable (fun y => pilotPoissonFourthDensity y * ‖primeColumn longPoints longWeight y χ‖ ^ 4) ∧
      (∫ y : ℝ, pilotPoissonFourthDensity y * ‖primeColumn longPoints longWeight y χ‖ ^ 4) ≤
        ((1 + 4 / sqrt 3) / 13) * fourthPrice) :
    (∑ χ ∈ primitiveFamily f, ‖characterTriple χ N length shortPoints longPoints longPoints
      shortWeight longWeight longWeight‖) / (f.totient : ℝ) ≤
      sqrt (N : ℝ) * (((1 + 4 / sqrt 3) / 13) * ChenSections.SharedWindows.density f *
        sqrt ((harmonicCap + pairCap *
          ∏ p ∈ f.primeFactors, (2 * (p : ℝ) - 3) / ((p : ℝ) * ((p : ℝ) - 2))) * fourthPrice)) := by
  let physicalDensity (y : ℝ) := ‖transform length (critical y)‖ / (2 * π)
  let long (χ : DirichletCharacter ℂ f) (y : ℝ) := ‖primeColumn longPoints longWeight y χ‖
  let short (χ : DirichletCharacter ℂ f) (y : ℝ) := ‖primeColumn shortPoints shortWeight y χ‖
  have densityMeasurable : Measurable physicalDensity := by
    exact (continuous_transform length).norm.measurable.div_const _
  have densityNonneg (y : ℝ) : 0 ≤ physicalDensity y := by unfold physicalDensity; positivity
  have densityBound (y : ℝ) : physicalDensity y ≤ pilotPoissonFourthDensity y := by
    have transformBound := ChenSections.SectionFour.QuadraticMellin.transform_bound lengthLower y
    rw [quadraticMellinAbs_eq] at transformBound
    unfold physicalDensity
    calc
      _ ≤ (1 / sqrt ((y ^ 2 + 9 / 4) * (y ^ 2 + 25 / 4))) / (2 * π) :=
        div_le_div_of_nonneg_right transformBound (by positivity)
      _ = 1 / (2 * π * sqrt ((y ^ 2 + 9 / 4) * (y ^ 2 + 25 / 4))) := by ring
      _ ≤ _ := pilotPoissonMellinBaseDensity_le y
  have longMeasurable (χ : DirichletCharacter ℂ f) : Measurable (long χ) := by
    unfold long primeColumn
    fun_prop
  have family := pilotPoissonPrimitiveDominatedIntegral_le squarefree odd shortPoints
    (fun p => shortWeight (log (p : ℝ))) long densityMeasurable densityNonneg densityBound
    shortPositive shortWeightBound harmonic spacing (fun χ _ => longMeasurable χ) longBound
  have term (χ : DirichletCharacter ℂ f) :
      ‖characterTriple χ N length shortPoints longPoints longPoints shortWeight longWeight longWeight‖ ≤
        sqrt (N : ℝ) * ∫ y : ℝ, physicalDensity y * short χ y * long χ y ^ 2 := by
    refine (characterTriple_norm χ NPositive lengthLower shortPoints longPoints longPoints
      shortWeight longWeight longWeight shortPositive longPositive longPositive).trans_eq ?_
    change sqrt (N : ℝ) / (2 * π) *
        (∫ y : ℝ, ‖transform length (critical y)‖ * (short χ y * long χ y * long χ y)) = _
    rw [show sqrt (N : ℝ) / (2 * π) = sqrt (N : ℝ) * (1 / (2 * π)) by ring,
      mul_assoc, ← integral_const_mul]
    congr 1
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun y => by unfold physicalDensity; ring
  calc
    _ ≤ (∑ χ ∈ primitiveFamily f, sqrt (N : ℝ) *
        ∫ y : ℝ, physicalDensity y * short χ y * long χ y ^ 2) / (f.totient : ℝ) :=
      div_le_div_of_nonneg_right (Finset.sum_le_sum fun χ _ => term χ) (Nat.cast_nonneg _)
    _ ≤ _ := by
      rw [← Finset.mul_sum, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left family (sqrt_nonneg _)

#print axioms pilotPoissonPrimitiveTriple_le

end

end UnifiedSievePilot
