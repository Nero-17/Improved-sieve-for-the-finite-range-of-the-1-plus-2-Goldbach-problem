import ChenSections.MiddleRevisedCentralFrequencyHighPhysicalIntegral
import ChenSections.MiddleRevisedCentralFrequencyLowPrime

namespace ChenSections.MiddleRevised

open Finset Real MeasureTheory LowerSwitchedProofMellin
open scoped Classical

noncomputable section

private def commonFrequencyHighMellinFactor (N : ℕ) (y : ℝ) : ℂ :=
  (1 / 4 : ℂ) * ((1 / (2 * π) : ℝ) : ℂ) *
    SectionFour.QuadraticMellin.transform (log (N : ℝ)) (critical y) * (N : ℂ) ^ critical y

private theorem commonFrequency_highMellinFactor_continuous {N : ℕ} (positive : 0 < N) :
    Continuous (commonFrequencyHighMellinFactor N) := by
  have NNonzero : (N : ℂ) ≠ 0 := by exact_mod_cast positive.ne'
  unfold commonFrequencyHighMellinFactor
  apply (continuous_const.mul (SectionFour.QuadraticMellin.continuous_transform _)).mul
  simp_rw [Complex.cpow_def_of_ne_zero NNonzero]
  unfold critical
  fun_prop

private theorem commonFrequency_highMellinFactor_norm {N : ℕ} (positive : 0 < N) (y : ℝ) :
    ‖commonFrequencyHighMellinFactor N y‖ = sqrt (N : ℝ) * ((1 / 4) *
      (‖SectionFour.QuadraticMellin.transform (log (N : ℝ)) (critical y)‖ / (2 * π))) := by
  unfold commonFrequencyHighMellinFactor
  simp only [norm_mul]
  rw [show ‖(1 / 4 : ℂ)‖ = (1 / 4 : ℝ) by norm_num,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ 1 / (2 * π) by positivity),
    ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr positive), critical_re,
    sqrt_eq_rpow]
  ring

private theorem commonFrequency_highColumnProduct_bounded {N : ℕ} (lengthLower : 90 ≤ log (N : ℝ))
    (r : ℕ) (character : ℕ → ℂ) : ∃ cap : ℝ, 0 ≤ cap ∧
      ∀ y, ‖commonFrequencyHighColumnProduct lengthLower r y character‖ ≤ cap := by
  let cap (points : Finset ℕ) (weight : ℝ → ℝ) :=
    ∑ p ∈ points, ‖(weight (log (p : ℝ)) : ℂ)‖ * ‖character p‖ * (p : ℝ) ^ (-(1 / 2) : ℝ)
  have capNonneg (points : Finset ℕ) (weight : ℝ → ℝ) : 0 ≤ cap points weight :=
    Finset.sum_nonneg (fun _ _ => by positivity)
  have columnCap (points : Finset ℕ) (weight : ℝ → ℝ) (primePos : ∀ p ∈ points, 0 < p) (y : ℝ) :
      ‖∑ p ∈ points, (weight (log (p : ℝ)) : ℂ) * (p : ℂ) ^ (-critical y) * character p‖ ≤
        cap points weight := by
    refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl ?_)
    intro p member
    simp only [norm_mul]
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr (primePos p member)),
      Complex.neg_re, critical_re]
    ring
  let differenceWeight (x : ℝ) :=
    (commonFrequencyLongWindow lengthLower).ramp x - (commonFrequencyUpperWindow lengthLower).ramp x
  let sumWeight (x : ℝ) :=
    (commonFrequencyLongWindow lengthLower).ramp x + (commonFrequencyUpperWindow lengthLower).ramp x
  let shortCap := cap (commonFrequencyShortPrimes N r) (commonFrequencyShortWindow lengthLower).ramp
  let differenceCap := cap (commonFrequencyLongDifferencePrimes N) differenceWeight
  let sumCap := cap ((range N).filter Nat.Prime) sumWeight
  have shortNonneg : 0 ≤ shortCap :=
    capNonneg (commonFrequencyShortPrimes N r) (commonFrequencyShortWindow lengthLower).ramp
  have differenceNonneg : 0 ≤ differenceCap := capNonneg (commonFrequencyLongDifferencePrimes N) differenceWeight
  have sumNonneg : 0 ≤ sumCap := capNonneg ((range N).filter Nat.Prime) sumWeight
  refine ⟨shortCap * differenceCap * sumCap, mul_nonneg (mul_nonneg shortNonneg differenceNonneg) sumNonneg, fun y => ?_⟩
  have shortBound := columnCap (commonFrequencyShortPrimes N r) (commonFrequencyShortWindow lengthLower).ramp
    (fun p member => (mem_filter.mp (mem_filter.mp member).1).2.pos) y
  have differenceBound := columnCap (commonFrequencyLongDifferencePrimes N) differenceWeight
    (fun p member => (mem_filter.mp (mem_filter.mp member).1).2.pos) y
  have sumBound := columnCap ((range N).filter Nat.Prime) sumWeight
    (fun p member => (mem_filter.mp member).2.pos) y
  simp only [commonFrequencyHighColumnProduct, norm_mul]
  exact mul_le_mul (mul_le_mul shortBound differenceBound (norm_nonneg _) shortNonneg) sumBound (norm_nonneg _)
    (mul_nonneg shortNonneg differenceNonneg)

private theorem commonFrequency_high_mellin_product_integrable {N : ℕ} (lengthLower : 90 ≤ log (N : ℝ))
    (positive : 0 < N) (r : ℕ) (character : ℕ → ℂ) :
    Integrable (fun y => commonFrequencyHighMellinFactor N y *
      commonFrequencyHighColumnProduct lengthLower r y character) := by
  obtain ⟨cap, capNonneg, capBound⟩ := commonFrequency_highColumnProduct_bounded lengthLower r character
  apply (commonFrequency_zero_density_integral.1.const_mul (sqrt (N : ℝ) * (1 / 4) * cap)).mono'
    ((commonFrequency_highMellinFactor_continuous positive).mul
      (commonFrequency_highColumnProduct_continuous lengthLower r character)).aestronglyMeasurable
  filter_upwards with y
  change ‖commonFrequencyHighMellinFactor N y * commonFrequencyHighColumnProduct lengthLower r y character‖ ≤ _
  rw [norm_mul, commonFrequency_highMellinFactor_norm positive]
  calc
    _ ≤ sqrt (N : ℝ) * ((1 / 4) *
        (‖SectionFour.QuadraticMellin.transform (log (N : ℝ)) (critical y)‖ / (2 * π))) * cap :=
      mul_le_mul_of_nonneg_left (capBound y) (by positivity)
    _ ≤ sqrt (N : ℝ) * ((1 / 4) * r009PoissonMellinDensity 0 y) * cap :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (commonFrequency_mellinKernel_le lengthLower y) (by norm_num)) (sqrt_nonneg _)) capNonneg
    _ = _ := by ring

private theorem commonFrequency_high_primeValue_eq_integral {N q : ℕ} (lengthLower : 90 ≤ log (N : ℝ))
    (positive : 0 < N) (r : ℕ) (χ : DirichletCharacter ℂ q) :
    commonFrequencyLowPrimeValue lengthLower r χ =
      ∫ y : ℝ, commonFrequencyHighMellinFactor N y *
        commonFrequencyHighColumnProduct lengthLower r y (fun p => χ p) := by
  have inversion := commonFrequency_high_mellin lengthLower positive r χ
  dsimp only at inversion
  unfold commonFrequencyLowPrimeValue
  rw [inversion, Complex.real_smul, ← mul_assoc, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  let short (p : ℕ) : ℂ := ((commonFrequencyShortWindow lengthLower).ramp (log (p : ℝ)) : ℂ) * χ p
  let long (p : ℕ) : ℂ := ((commonFrequencyLongWindow lengthLower).ramp (log (p : ℝ)) : ℂ) * χ p
  let upper (p : ℕ) : ℂ := ((commonFrequencyUpperWindow lengthLower).ramp (log (p : ℝ)) : ℂ) * χ p
  have shortColumn : column (commonFrequencyShortPrimes N r) short (critical y) =
      ∑ p ∈ commonFrequencyShortPrimes N r,
        ((commonFrequencyShortWindow lengthLower).ramp (log (p : ℝ)) : ℂ) * (p : ℂ) ^ (-critical y) * χ p :=
    Finset.sum_congr rfl (fun p _ => by unfold short; ring)
  have differenceColumn : column (commonFrequencyLongDifferencePrimes N) (fun p => long p - upper p) (critical y) =
      ∑ p ∈ commonFrequencyLongDifferencePrimes N,
        (((commonFrequencyLongWindow lengthLower).ramp (log (p : ℝ)) -
          (commonFrequencyUpperWindow lengthLower).ramp (log (p : ℝ)) : ℝ) : ℂ) *
            (p : ℂ) ^ (-critical y) * χ p :=
    Finset.sum_congr rfl (fun p _ => by unfold long upper; rw [Complex.ofReal_sub]; ring)
  have sumColumn : column ((range N).filter Nat.Prime) (fun p => long p + upper p) (critical y) =
      ∑ p ∈ (range N).filter Nat.Prime,
        (((commonFrequencyLongWindow lengthLower).ramp (log (p : ℝ)) +
          (commonFrequencyUpperWindow lengthLower).ramp (log (p : ℝ)) : ℝ) : ℂ) *
            (p : ℂ) ^ (-critical y) * χ p :=
    Finset.sum_congr rfl (fun p _ => by unfold long upper; rw [Complex.ofReal_add]; ring)
  change (1 / 4 * ((1 / (2 * π) : ℝ) : ℂ) : ℂ) *
      (SectionFour.QuadraticMellin.transform (log (N : ℝ)) (critical y) *
        ((N : ℂ) ^ critical y * column (commonFrequencyShortPrimes N r) short (critical y) *
          column (commonFrequencyLongDifferencePrimes N) (fun p => long p - upper p) (critical y) *
          column ((range N).filter Nat.Prime) (fun p => long p + upper p) (critical y))) = _
  rw [shortColumn, differenceColumn, sumColumn]
  unfold commonFrequencyHighMellinFactor commonFrequencyHighColumnProduct
  ring

/-- The actual signed high-conductor part before physical compensation and normalization. -/
private theorem commonFrequency_high_primeBlock_integral {N : ℕ} (lengthLower : 90 ≤ log (N : ℝ))
    (positive : 0 < N) (selected : Finset ℕ) (pair : UpperSwitchSelbergPair) :
    let weighted (y : ℝ) := commonFrequencyHighMellinFactor N y *
      upperSwitchSelbergSpectralBlockValue N selected pair (upperSwitchSelbergNonprincipalCharacters selected pair)
        (fun χ => commonFrequencyHighColumnProduct lengthLower pair.r y (fun p => χ p))
    Integrable weighted ∧
      (∫ y : ℝ, weighted y) = upperSwitchSelbergSpectralBlockValue N selected pair
        (upperSwitchSelbergNonprincipalCharacters selected pair) (commonFrequencyLowPrimeValue lengthLower pair.r) := by
  intro weighted
  let term (characters : UpperSwitchSelbergCharacters selected pair) (y : ℝ) :=
    upperSwitchSelbergSpectralPhase N characters * (commonFrequencyHighMellinFactor N y *
      commonFrequencyHighColumnProduct lengthLower pair.r y (fun p => upperSwitchSelbergGluedCharacter characters p))
  have termIntegrable (characters : UpperSwitchSelbergCharacters selected pair) : Integrable (term characters) :=
    (commonFrequency_high_mellin_product_integrable lengthLower positive pair.r _).const_mul _
  have identity (y : ℝ) : weighted y = (upperSwitchSelbergSpectralAmplitude N selected pair : ℂ) *
      ∑ characters ∈ upperSwitchSelbergNonprincipalCharacters selected pair, term characters y := by
    unfold weighted upperSwitchSelbergSpectralBlockValue
    rw [mul_left_comm, Finset.mul_sum]
    apply congrArg ((upperSwitchSelbergSpectralAmplitude N selected pair : ℂ) * ·)
    exact Finset.sum_congr rfl (fun characters _ => by unfold term; ring)
  have identityFun : weighted = fun y => (upperSwitchSelbergSpectralAmplitude N selected pair : ℂ) *
      ∑ characters ∈ upperSwitchSelbergNonprincipalCharacters selected pair, term characters y := funext identity
  rw [identityFun]
  refine ⟨(integrable_finsetSum _ (fun characters _ => termIntegrable characters)).const_mul _, ?_⟩
  rw [integral_const_mul, integral_finsetSum _ (fun characters _ => termIntegrable characters)]
  unfold upperSwitchSelbergSpectralBlockValue
  apply congrArg ((upperSwitchSelbergSpectralAmplitude N selected pair : ℂ) * ·)
  apply Finset.sum_congr rfl
  intro characters _
  unfold term
  rw [integral_const_mul, commonFrequency_high_primeValue_eq_integral lengthLower positive]

def sprintTailSwitchedLegacyHighEnvelope {N : ℕ} (lower : 90 ≤ log (N : ℝ)) : ℝ :=
  ∑ head ∈ upperSwitchSelbergHeadPrimes.powerset,
    ∑ pair ∈ upperSwitchSelbergHighPairs N (log (N : ℝ)) head,
      ‖upperSwitchSelbergSpectralBlockValue N head pair (upperSwitchSelbergNonprincipalCharacters head pair)
        (commonFrequencyLowPrimeValue lower pair.r)‖

/-- The historical high proof bounds the sum of individual norms, which is
monotone under the retained-pair restriction. -/
theorem sprintTailSwitched_legacyHighEnvelope_le_integral {N : ℕ}
    (lower : 90 ≤ log (N : ℝ)) (positive : 0 < N) :
    upperSwitchSelbergLargeCorrection N 7 * sprintTailSwitchedLegacyHighEnvelope lower ≤ sqrt (N : ℝ) *
      ∫ height : ℝ, (1 / 4) *
        (‖SectionFour.QuadraticMellin.transform (log (N : ℝ)) (critical height)‖ / (2 * π)) *
        (upperSwitchSelbergLargeCorrection N 7 * commonFrequencyHighBlockNormSum lower height) := by
  let correction := upperSwitchSelbergLargeCorrection N 7
  let heads := upperSwitchSelbergHeadPrimes.powerset
  let pairs := upperSwitchSelbergHighPairs N (log (N : ℝ))
  let block (head : Finset ℕ) (pair : UpperSwitchSelbergPair) (height : ℝ) :=
    commonFrequencyHighMellinFactor N height *
      upperSwitchSelbergSpectralBlockValue N head pair (upperSwitchSelbergNonprincipalCharacters head pair)
        (fun χ => commonFrequencyHighColumnProduct lower pair.r height (fun p => χ p))
  have blockIntegrable (head : Finset ℕ) (pair : UpperSwitchSelbergPair) : Integrable (block head pair) :=
    (commonFrequency_high_primeBlock_integral lower positive head pair).1
  have identity (head : Finset ℕ) (pair : UpperSwitchSelbergPair) :
      (∫ height, block head pair height) =
        upperSwitchSelbergSpectralBlockValue N head pair (upperSwitchSelbergNonprincipalCharacters head pair)
          (commonFrequencyLowPrimeValue lower pair.r) :=
    (commonFrequency_high_primeBlock_integral lower positive head pair).2
  have pullIntegral : (∑ head ∈ heads, ∑ pair ∈ pairs head, ∫ height, ‖block head pair height‖) =
      ∫ height, ∑ head ∈ heads, ∑ pair ∈ pairs head, ‖block head pair height‖ := by
    rw [integral_finsetSum _ (fun head _ => integrable_finsetSum _ (fun pair _ => (blockIntegrable head pair).norm))]
    apply sum_congr rfl
    intro head _
    rw [integral_finsetSum _ (fun pair _ => (blockIntegrable head pair).norm)]
  calc
    _ ≤ correction * ∑ head ∈ heads, ∑ pair ∈ pairs head, ∫ height, ‖block head pair height‖ := by
      apply mul_le_mul_of_nonneg_left _ (upperSwitchSelbergLargeCorrection_pos N 7).le
      apply sum_le_sum
      intro head _
      apply sum_le_sum
      intro pair _
      rw [← identity]
      exact norm_integral_le_integral_norm (block head pair)
    _ = _ := by
      rw [pullIntegral, ← integral_const_mul, ← integral_const_mul]
      congr 1
      funext height
      unfold block commonFrequencyHighBlockNormSum heads pairs correction
      simp only [norm_mul, ← Finset.mul_sum, commonFrequency_highMellinFactor_norm positive]
      ring

theorem sprintTailSwitched_legacyHighEnvelope_at105 [GeneralizedRiemannHypothesis] {N : ℕ}
    (positive : 0 < N) (tail : 280 ≤ log (N : ℝ))
    (shortMass : ∀ r, (∑ p ∈ commonFrequencyShortEnergyPrimes N r,
      ((commonFrequencyShortWindow ((by norm_num : (90 : ℝ) ≤ 280).trans tail)).ramp (log (p : ℝ))) ^ 2 / (p : ℝ)) ≤ 1.33217)
    (longMass : (∑ p ∈ commonFrequencyLongDifferencePrimes N,
      ((commonFrequencyLongWindow ((by norm_num : (90 : ℝ) ≤ 280).trans tail)).ramp (log (p : ℝ)) -
        (commonFrequencyUpperWindow ((by norm_num : (90 : ℝ) ≤ 280).trans tail)).ramp (log (p : ℝ))) ^ 2 / (p : ℝ)) ≤ 0.31234) :
    let lower := (by norm_num : (90 : ℝ) ≤ 280).trans tail
    let length := log (N : ℝ)
    let factor := commonFrequencyHighConductorFactor length 105 1.33217
    let mellin := commonFrequencyHighMellinPrice 1.33217 0.31234 2.154 0.34506 length
    upperSwitchSelbergLargeCorrection N 7 * sprintTailSwitchedLegacyHighEnvelope lower ≤
      (8 * upperSwitchSelbergHeadDensity N) * sqrt (N : ℝ) * (factor * mellin) := by
  intro lower length factor mellin
  have factorNonneg : 0 ≤ factor := by unfold factor commonFrequencyHighConductorFactor; positivity
  have densityNonneg : 0 ≤ 8 * upperSwitchSelbergHeadDensity N :=
    mul_nonneg (by norm_num) (upperSwitchSelbergHeadDensity_pos N).le
  have integral := commonFrequency_physical_high_integral_le lower
    (mul_nonneg (mul_nonneg densityNonneg factorNonneg) (sqrt_nonneg (1.33217 * 0.31234)))
    (by norm_num : (0 : ℝ) ≤ 2.154) (by norm_num : (0 : ℝ) ≤ 0.34506)
    (commonFrequency_physical_high_frequency_oneHundredFive_full_le tail shortMass longMass)
  refine (sprintTailSwitched_legacyHighEnvelope_le_integral lower positive).trans ?_
  refine (mul_le_mul_of_nonneg_left integral.2 (sqrt_nonneg _)).trans_eq ?_
  unfold mellin commonFrequencyHighMellinPrice
  ring

#print axioms sprintTailSwitched_legacyHighEnvelope_le_integral
#print axioms sprintTailSwitched_legacyHighEnvelope_at105

end

end ChenSections.MiddleRevised
