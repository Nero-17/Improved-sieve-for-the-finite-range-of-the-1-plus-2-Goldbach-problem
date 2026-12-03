import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic

namespace UnifiedSievePilot

open Filter Finset MeasureTheory Real

noncomputable section

/-- Cauchy–Schwarz against a nonnegative real density, including integrability
of the product from the two weighted square integrals. -/
theorem pilotPoissonWeightedCauchy {density left right : ℝ → ℝ}
    (densityMeasurable : Measurable density) (leftMeasurable : Measurable left)
    (rightMeasurable : Measurable right)
    (densityNonneg : ∀ y, 0 ≤ density y) (leftNonneg : ∀ y, 0 ≤ left y)
    (rightNonneg : ∀ y, 0 ≤ right y)
    (leftSquare : Integrable (fun y => density y * left y ^ 2))
    (rightSquare : Integrable (fun y => density y * right y ^ 2)) :
    Integrable (fun y => density y * left y * right y) ∧
      (∫ y : ℝ, density y * left y * right y) ≤
        sqrt (∫ y : ℝ, density y * left y ^ 2) * sqrt (∫ y : ℝ, density y * right y ^ 2) := by
  let weightedLeft (y : ℝ) := sqrt (density y) * left y
  let weightedRight (y : ℝ) := sqrt (density y) * right y
  have productIdentity (y : ℝ) :
      weightedLeft y * weightedRight y = density y * left y * right y := by
    unfold weightedLeft weightedRight
    calc
      _ = (sqrt (density y)) ^ 2 * left y * right y := by ring
      _ = _ := by rw [Real.sq_sqrt (densityNonneg y)]
  have squareLeft (y : ℝ) : weightedLeft y ^ 2 = density y * left y ^ 2 := by
    unfold weightedLeft
    rw [mul_pow, Real.sq_sqrt (densityNonneg y)]
  have squareRight (y : ℝ) : weightedRight y ^ 2 = density y * right y ^ 2 := by
    unfold weightedRight
    rw [mul_pow, Real.sq_sqrt (densityNonneg y)]
  have squareLeftIntegrable : Integrable (fun y => weightedLeft y ^ 2) :=
    leftSquare.congr (Eventually.of_forall fun y => (squareLeft y).symm)
  have squareRightIntegrable : Integrable (fun y => weightedRight y ^ 2) :=
    rightSquare.congr (Eventually.of_forall fun y => (squareRight y).symm)
  have leftWeightedMeasurable : Measurable weightedLeft := by unfold weightedLeft; fun_prop
  have rightWeightedMeasurable : Measurable weightedRight := by unfold weightedRight; fun_prop
  have leftWeightedNonneg (y : ℝ) : 0 ≤ weightedLeft y :=
    mul_nonneg (sqrt_nonneg _) (leftNonneg y)
  have rightWeightedNonneg (y : ℝ) : 0 ≤ weightedRight y :=
    mul_nonneg (sqrt_nonneg _) (rightNonneg y)
  have integrable : Integrable (fun y => weightedLeft y * weightedRight y) := by
    refine ((squareLeftIntegrable.add squareRightIntegrable).div_const 2).mono'
      (leftWeightedMeasurable.mul rightWeightedMeasurable).aestronglyMeasurable
      (Eventually.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (leftWeightedNonneg y) (rightWeightedNonneg y))]
    exact (show weightedLeft y * weightedRight y ≤ (weightedLeft y ^ 2 + weightedRight y ^ 2) / 2
      by nlinarith only [sq_nonneg (weightedLeft y - weightedRight y)])
  have leftLp : MemLp weightedLeft 2 volume :=
    (memLp_two_iff_integrable_sq leftWeightedMeasurable.aestronglyMeasurable).2 squareLeftIntegrable
  have rightLp : MemLp weightedRight 2 volume :=
    (memLp_two_iff_integrable_sq rightWeightedMeasurable.aestronglyMeasurable).2 squareRightIntegrable
  have conjugate : (2 : ℝ).HolderConjugate 2 := by
    constructor <;> norm_num
  have bound := integral_mul_le_Lp_mul_Lq_of_nonneg conjugate
    (Eventually.of_forall leftWeightedNonneg) (Eventually.of_forall rightWeightedNonneg)
    (by simpa using leftLp) (by simpa using rightLp)
  simp_rw [Real.rpow_two, ← Real.sqrt_eq_rpow, productIdentity, squareLeft, squareRight] at bound
  exact ⟨integrable.congr (Eventually.of_forall productIdentity), bound⟩

/-- The two long primes of a switched band have the same height column.
Cauchy pairs its fourth moment with the short column's second moment. -/
theorem pilotPoissonSwitchedIntegral_le {density short long : ℝ → ℝ}
    (densityMeasurable : Measurable density) (shortMeasurable : Measurable short)
    (longMeasurable : Measurable long) (densityNonneg : ∀ y, 0 ≤ density y)
    (shortNonneg : ∀ y, 0 ≤ short y)
    (shortSquare : Integrable (fun y => density y * short y ^ 2))
    (longFourth : Integrable (fun y => density y * long y ^ 4)) :
    Integrable (fun y => density y * short y * long y ^ 2) ∧
      (∫ y : ℝ, density y * short y * long y ^ 2) ≤
        sqrt (∫ y : ℝ, density y * short y ^ 2) * sqrt (∫ y : ℝ, density y * long y ^ 4) := by
  simpa only [← pow_mul, show (2 : ℕ) * 2 = 4 by decide] using
    pilotPoissonWeightedCauchy densityMeasurable shortMeasurable
      (longMeasurable.pow_const 2) densityNonneg shortNonneg
      (fun y => sq_nonneg (long y)) shortSquare
      (longFourth.congr (Eventually.of_forall fun y => by simp only [← pow_mul, show (2 : ℕ) * 2 = 4 by decide]))

/-- Finite-character Cauchy with an explicit nonnegative weight per character.
The two square sums can be estimated separately before grouping conductors. -/
theorem pilotPoissonCharacterCauchy {α : Type*} (characters : Finset α)
    (weight shortMoment longMoment : α → ℝ)
    (weightNonneg : ∀ χ ∈ characters, 0 ≤ weight χ)
    (shortNonneg : ∀ χ ∈ characters, 0 ≤ shortMoment χ)
    (longNonneg : ∀ χ ∈ characters, 0 ≤ longMoment χ) :
    (∑ χ ∈ characters, weight χ * (sqrt (shortMoment χ) * sqrt (longMoment χ))) ≤
      sqrt ((∑ χ ∈ characters, weight χ * shortMoment χ) *
        (∑ χ ∈ characters, weight χ * longMoment χ)) := by
  let weightedShort (χ : α) := sqrt (weight χ * shortMoment χ)
  let weightedLong (χ : α) := sqrt (weight χ * longMoment χ)
  have productIdentity (χ : α) (member : χ ∈ characters) :
      weight χ * (sqrt (shortMoment χ) * sqrt (longMoment χ)) =
        weightedShort χ * weightedLong χ := by
    unfold weightedShort weightedLong
    rw [Real.sqrt_mul (weightNonneg χ member), Real.sqrt_mul (weightNonneg χ member)]
    calc
      _ = (sqrt (weight χ) * sqrt (weight χ)) * (sqrt (shortMoment χ) * sqrt (longMoment χ)) := by
        rw [mul_self_sqrt (weightNonneg χ member)]
      _ = _ := by ring
  have shorter (χ : α) (member : χ ∈ characters) : weightedShort χ ^ 2 = weight χ * shortMoment χ :=
    Real.sq_sqrt (mul_nonneg (weightNonneg χ member) (shortNonneg χ member))
  have longer (χ : α) (member : χ ∈ characters) : weightedLong χ ^ 2 = weight χ * longMoment χ :=
    Real.sq_sqrt (mul_nonneg (weightNonneg χ member) (longNonneg χ member))
  have comparison := Finset.sum_mul_sq_le_sq_mul_sq characters weightedShort weightedLong
  rw [Finset.sum_congr rfl (fun χ member => shorter χ member),
    Finset.sum_congr rfl (fun χ member => longer χ member),
    ← Finset.sum_congr rfl (fun χ member => productIdentity χ member)] at comparison
  calc
    _ = sqrt ((∑ χ ∈ characters, weight χ * (sqrt (shortMoment χ) * sqrt (longMoment χ))) ^ 2) :=
      (Real.sqrt_sq (Finset.sum_nonneg
        (fun χ member => mul_nonneg (weightNonneg χ member) (by positivity)))).symm
    _ ≤ _ := Real.sqrt_le_sqrt comparison

/-- The Mellin product over a finite character family is bounded by the
weighted short second moments and weighted long fourth moments.
The majorant may replace the physical Mellin density on both moments. -/
theorem pilotPoissonFamilyIntegral_le {α : Type*} (characters : Finset α)
    (weight : α → ℝ) (short long : α → ℝ → ℝ)
    {density majorant : ℝ → ℝ}
    (densityMeasurable : Measurable density) (majorantMeasurable : Measurable majorant)
    (densityNonneg : ∀ y, 0 ≤ density y) (densityBound : ∀ y, density y ≤ majorant y)
    (weightNonneg : ∀ χ ∈ characters, 0 ≤ weight χ)
    (shortMeasurable : ∀ χ ∈ characters, Measurable (short χ))
    (longMeasurable : ∀ χ ∈ characters, Measurable (long χ))
    (shortNonneg : ∀ χ ∈ characters, ∀ y, 0 ≤ short χ y)
    (shortSquare : ∀ χ ∈ characters, Integrable (fun y => majorant y * short χ y ^ 2))
    (longFourth : ∀ χ ∈ characters, Integrable (fun y => majorant y * long χ y ^ 4)) :
    (∑ χ ∈ characters, weight χ * (∫ y : ℝ, density y * short χ y * long χ y ^ 2)) ≤
      sqrt ((∑ χ ∈ characters, weight χ * (∫ y : ℝ, majorant y * short χ y ^ 2)) *
        (∑ χ ∈ characters, weight χ * (∫ y : ℝ, majorant y * long χ y ^ 4))) := by
  have majorantNonneg (y : ℝ) : 0 ≤ majorant y := (densityNonneg y).trans (densityBound y)
  have pointwise (χ : α) (member : χ ∈ characters) (y : ℝ) :
      density y * short χ y * long χ y ^ 2 ≤ majorant y * short χ y * long χ y ^ 2 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (densityBound y) (shortNonneg χ member y))
      (sq_nonneg _)
  calc
    _ ≤ ∑ χ ∈ characters, weight χ *
        (sqrt (∫ y : ℝ, majorant y * short χ y ^ 2) *
          sqrt (∫ y : ℝ, majorant y * long χ y ^ 4)) := by
      apply Finset.sum_le_sum
      intro χ member
      have shortMeasured := shortMeasurable χ member
      have longMeasured := longMeasurable χ member
      have cauchy := pilotPoissonSwitchedIntegral_le majorantMeasurable shortMeasured longMeasured
        majorantNonneg (shortNonneg χ member) (shortSquare χ member) (longFourth χ member)
      have physicalMeasurable : Measurable (fun y => density y * short χ y * long χ y ^ 2) := by
        fun_prop
      have physicalIntegrable : Integrable (fun y => density y * short χ y * long χ y ^ 2) := by
        refine cauchy.1.mono' physicalMeasurable.aestronglyMeasurable
          (Eventually.of_forall fun y => ?_)
        rw [Real.norm_of_nonneg (mul_nonneg
          (mul_nonneg (densityNonneg y) (shortNonneg χ member y)) (sq_nonneg _))]
        exact pointwise χ member y
      exact mul_le_mul_of_nonneg_left
        ((integral_mono physicalIntegrable cauchy.1 (pointwise χ member)).trans cauchy.2)
        (weightNonneg χ member)
    _ ≤ _ := by
      apply pilotPoissonCharacterCauchy characters _ _ _ weightNonneg
      · exact fun χ _ => integral_nonneg fun y => mul_nonneg (majorantNonneg y) (sq_nonneg _)
      · exact fun χ _ => integral_nonneg fun y => mul_nonneg (majorantNonneg y) (by positivity)

#print axioms pilotPoissonSwitchedIntegral_le
#print axioms pilotPoissonCharacterCauchy
#print axioms pilotPoissonFamilyIntegral_le

end

end UnifiedSievePilot
