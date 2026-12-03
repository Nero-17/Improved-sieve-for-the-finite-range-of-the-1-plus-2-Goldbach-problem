import SprintRosserLargest
import RosserAverage
import Mathlib.MeasureTheory.Integral.Prod

namespace UnifiedSievePilot

open MeasureTheory Set

noncomputable section

def rosserUnitDraw : Measure ℝ := volume.restrict (Icc 0 1)

instance rosserUnitDraw_probability : IsProbabilityMeasure rosserUnitDraw := by
  constructor
  simp [rosserUnitDraw, Real.volume_Icc]

def rosserInsertDraw {Ω : Type*} (prime : ℕ) (draw : ℝ → ℝ) (labels : Ω → ℕ → ℝ)
    (sample : ℝ × Ω) (coordinate : ℕ) : ℝ :=
  if coordinate = prime then draw sample.1 else labels sample.2 coordinate

def normalizedRosserMeanGap {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (density : ℕ → ℝ)
    (labels : Ω → ℕ → ℝ) (capacity : ℝ) (primes : List ℕ) : ℝ × ℝ :=
  (∫ sample, (normalizedRosserFixedGap density (labels sample) capacity primes).1 ∂μ,
   ∫ sample, (normalizedRosserFixedGap density (labels sample) capacity primes).2 ∂μ)

theorem normalizedRosserFixedGap_integrable {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (density : ℕ → ℝ) (labels : Ω → ℕ → ℝ)
    (labelsMeasurable : ∀ p, Measurable (fun sample => labels sample p)) (capacity : Ω → ℝ)
    (capacityMeasurable : Measurable capacity) (primes : List ℕ) :
    Integrable (fun sample => (normalizedRosserFixedGap density (labels sample) (capacity sample) primes).1) μ ∧
    Integrable (fun sample => (normalizedRosserFixedGap density (labels sample) (capacity sample) primes).2) μ := by
  have sumMeasurable (selected : List ℕ) : Measurable (fun sample => (selected.map (labels sample)).sum) := by
    induction selected with
    | nil => exact measurable_const
    | cons p remaining ih =>
      simp only [List.map_cons, List.sum_cons]
      change Measurable ((fun input : ℝ × ℝ => input.1 + input.2) ∘
        (fun sample : Ω => (labels sample p, (remaining.map (labels sample)).sum)))
      exact measurable_add.comp ((labelsMeasurable p).prodMk ih)
  have testMeasurable (selected : List ℕ) (p : ℕ) :
      MeasurableSet {sample | actualLabelPass (labels sample) (capacity sample) selected p = true} := by
    simpa only [actualLabelPass, decide_eq_true_eq, Pi.add_apply, Pi.mul_apply] using
      measurableSet_lt ((sumMeasurable selected).add (measurable_const.mul (labelsMeasurable p)))
        capacityMeasurable
  obtain ⟨upper, lower⟩ := integrable_rosserMass μ density
    (fun sample => actualLabelPass (labels sample) (capacity sample)) testMeasurable primes []
  have survival : Integrable (fun _ : Ω => sieveProduct density primes) μ := integrable_const _
  refine ⟨((upper.sub survival).div_const (sieveProduct density primes)).congr ?_,
    ((survival.sub lower).div_const (sieveProduct density primes)).congr ?_⟩
  · exact Filter.Eventually.of_forall fun sample => congrArg (· / sieveProduct density primes)
      (firstRejectionDecomposition density (actualLabelPass (labels sample) (capacity sample)) primes []).1
  · exact Filter.Eventually.of_forall fun sample => congrArg (· / sieveProduct density primes)
      (firstRejectionDecomposition density (actualLabelPass (labels sample) (capacity sample)) primes []).2

private theorem integral_quotient_linear {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) (factor divisor : ℝ) :
    (∫ sample, (f sample + factor * g sample) / divisor ∂μ) =
      ((∫ sample, f sample ∂μ) + factor * (∫ sample, g sample ∂μ)) / divisor := by
  rw [integral_div, integral_add hf (hg.const_mul factor), integral_const_mul]

/-- Independent averaging commutes with the largest-prime step for the
actual Rosser threshold and density. This supplies the finite recursion
used to compare the exact physical list with the continuous mass. -/
theorem normalizedRosserMeanGap_cons {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (density : ℕ → ℝ)
    (labels : Ω → ℕ → ℝ) (labelsMeasurable : ∀ p, Measurable (fun sample => labels sample p))
    (draw : ℝ → ℝ) (drawMeasurable : Measurable draw) (capacity : ℝ)
    (largest : ℕ) (primes : List ℕ) (fresh : largest ∉ primes)
    (densityBelow : ∀ p ∈ largest :: primes, density p < 1) :
    (normalizedRosserMeanGap (rosserUnitDraw.prod μ) density (rosserInsertDraw largest draw labels)
      capacity (largest :: primes)).1 =
      ((normalizedRosserMeanGap μ density labels capacity primes).1 + density largest *
        (∫ value in Icc (0 : ℝ) 1, if 3 * draw value < capacity then
          (normalizedRosserMeanGap μ density labels (capacity - draw value) primes).2 else 1)) /
          (1 - density largest) ∧
    (normalizedRosserMeanGap (rosserUnitDraw.prod μ) density (rosserInsertDraw largest draw labels)
      capacity (largest :: primes)).2 =
      ((normalizedRosserMeanGap μ density labels capacity primes).2 + density largest *
        (∫ value in Icc (0 : ℝ) 1,
          (normalizedRosserMeanGap μ density labels (capacity - draw value) primes).1)) /
          (1 - density largest) := by
  have tailPositive : 0 < sieveProduct density primes := sieveProduct_pos
    (fun p member => densityBelow p (List.mem_cons_of_mem _ member))
  have largestBelow : density largest < 1 := densityBelow _ (by simp)
  let jointLabels := rosserInsertDraw largest draw labels
  have jointMeasurable (p : ℕ) : Measurable (fun input : ℝ × Ω => jointLabels input p) := by
    by_cases equals : p = largest
    · simpa [jointLabels, rosserInsertDraw, equals, Function.comp_def] using drawMeasurable.comp measurable_fst
    · simpa [jointLabels, rosserInsertDraw, equals, Function.comp_def] using (labelsMeasurable p).comp measurable_snd
  have joint := normalizedRosserFixedGap_integrable (rosserUnitDraw.prod μ) density
    jointLabels jointMeasurable (fun _ => capacity) measurable_const (largest :: primes)
  have solo (level : ℝ) := normalizedRosserFixedGap_integrable μ density labels labelsMeasurable
    (fun _ => level) measurable_const primes
  have reduced (value : ℝ) (sample : Ω) (level : ℝ) :
      normalizedRosserFixedGap density (jointLabels (value, sample)) level primes =
        normalizedRosserFixedGap density (labels sample) level primes := by
    apply normalizedRosserFixedGap_congr
    intro p member
    have differs : p ≠ largest := fun equals => fresh (equals ▸ member)
    simp [jointLabels, rosserInsertDraw, differs]
  have jointAtLargest (value : ℝ) (sample : Ω) : jointLabels (value, sample) largest = draw value := by
    simp [jointLabels, rosserInsertDraw]
  have upperAt (value : ℝ) (sample : Ω) :=
    (normalizedRosserFixedGap_cons density (jointLabels (value, sample)) capacity largest primes
      tailPositive largestBelow).1
  have lowerAt (value : ℝ) (sample : Ω) :=
    (normalizedRosserFixedGap_cons density (jointLabels (value, sample)) capacity largest primes
      tailPositive largestBelow).2
  simp_rw [jointAtLargest, reduced] at upperAt lowerAt
  let upperResponse (value : ℝ) := if 3 * draw value < capacity then
      (normalizedRosserMeanGap μ density labels (capacity - draw value) primes).2 else 1
  let lowerResponse (value : ℝ) := (normalizedRosserMeanGap μ density labels (capacity - draw value) primes).1
  have residual := normalizedRosserFixedGap_integrable (rosserUnitDraw.prod μ) density
    (fun input => labels input.2) (fun p => (labelsMeasurable p).comp measurable_snd)
    (fun input => capacity - draw input.1) (measurable_const.sub (drawMeasurable.comp measurable_fst)) primes
  have lowerIntegrable : Integrable lowerResponse rosserUnitDraw := residual.1.integral_prod_left
  have upperIntegrable : Integrable upperResponse rosserUnitDraw := by
    have passes : MeasurableSet {value | 3 * draw value < capacity} :=
      measurableSet_lt (measurable_const.mul drawMeasurable) measurable_const
    apply ((residual.2.integral_prod_left.indicator passes).add
      ((integrable_const (1 : ℝ)).indicator passes.compl)).congr
    exact Filter.Eventually.of_forall fun value => by
      by_cases accepted : 3 * draw value < capacity <;>
        simp [Set.indicator, accepted, upperResponse, normalizedRosserMeanGap]
  have integrateUpper (value : ℝ) :
      (∫ sample, (normalizedRosserFixedGap density (jointLabels (value, sample)) capacity
        (largest :: primes)).1 ∂μ) =
      ((normalizedRosserMeanGap μ density labels capacity primes).1 + density largest * upperResponse value) /
        (1 - density largest) := by
    calc
      _ = ∫ sample, ((normalizedRosserFixedGap density (labels sample) capacity primes).1 + density largest *
          (if 3 * draw value < capacity then
            (normalizedRosserFixedGap density (labels sample) (capacity - draw value) primes).2 else 1)) /
            (1 - density largest) ∂μ := integral_congr_ae (Filter.Eventually.of_forall (upperAt value))
      _ = _ := by
        by_cases accepted : 3 * draw value < capacity
        · simpa [accepted, upperResponse, normalizedRosserMeanGap] using
            integral_quotient_linear (solo capacity).1 (solo (capacity - draw value)).2
              (density largest) (1 - density largest)
        · simpa [accepted, upperResponse, normalizedRosserMeanGap, Measure.real] using
            integral_quotient_linear (solo capacity).1 (integrable_const (1 : ℝ))
              (density largest) (1 - density largest)
  have integrateLower (value : ℝ) :
      (∫ sample, (normalizedRosserFixedGap density (jointLabels (value, sample)) capacity
        (largest :: primes)).2 ∂μ) =
      ((normalizedRosserMeanGap μ density labels capacity primes).2 + density largest * lowerResponse value) /
        (1 - density largest) := by
    calc
      _ = ∫ sample, ((normalizedRosserFixedGap density (labels sample) capacity primes).2 + density largest *
          (normalizedRosserFixedGap density (labels sample) (capacity - draw value) primes).1) /
            (1 - density largest) ∂μ := integral_congr_ae (Filter.Eventually.of_forall (lowerAt value))
      _ = _ := integral_quotient_linear (solo capacity).2 (solo (capacity - draw value)).1
        (density largest) (1 - density largest)
  constructor
  · change (∫ input, (normalizedRosserFixedGap density (jointLabels input) capacity
        (largest :: primes)).1 ∂rosserUnitDraw.prod μ) = _
    rw [integral_prod _ joint.1]
    simp_rw [integrateUpper]
    simpa [rosserUnitDraw, upperResponse, Measure.real] using integral_quotient_linear
      (integrable_const (μ := rosserUnitDraw) (normalizedRosserMeanGap μ density labels capacity primes).1)
      upperIntegrable (density largest) (1 - density largest)
  · change (∫ input, (normalizedRosserFixedGap density (jointLabels input) capacity
        (largest :: primes)).2 ∂rosserUnitDraw.prod μ) = _
    rw [integral_prod _ joint.2]
    simp_rw [integrateLower]
    simpa [rosserUnitDraw, lowerResponse, Measure.real] using integral_quotient_linear
      (integrable_const (μ := rosserUnitDraw) (normalizedRosserMeanGap μ density labels capacity primes).2)
      lowerIntegrable (density largest) (1 - density largest)

#print axioms normalizedRosserMeanGap_cons

end

end UnifiedSievePilot
