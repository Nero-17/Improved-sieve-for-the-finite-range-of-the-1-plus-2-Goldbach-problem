import RosserSandwich
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FunProp

namespace UnifiedSievePilot

open MeasureTheory Set
open scoped ENNReal

noncomputable section

theorem integrable_rosserMass {Ω α : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (g : α → ℝ) (passes : Ω → List α → α → Bool)
    (hm : ∀ w p, MeasurableSet {x | passes x w p = true}) (ps w : List α) :
    Integrable (fun x => (rosserMass g (passes x) ps w).1) μ ∧
    Integrable (fun x => (rosserMass g (passes x) ps w).2) μ := by
  induction ps generalizing w with
  | nil => exact ⟨integrable_const 1,integrable_const 1⟩
  | cons p ps ih =>
    obtain ⟨hsu,hsl⟩ := ih w
    obtain ⟨htu,htl⟩ := ih (p::w)
    refine ⟨hsu.sub ?_,hsl.sub (htu.const_mul (g p))⟩
    refine Integrable.congr (Integrable.indicator (htl.const_mul (g p)) (hm w p)) ?_
    filter_upwards [] with x
    by_cases h : passes x w p = true
    · simp [h]
    · simp [h]


def uniformLabelDraws (coordinates : Finset ℕ) : Measure ((↥coordinates) → ℝ) :=
  Measure.pi (fun _ : ↥coordinates => volume.restrict (Icc (0 : ℝ) 1))

theorem uniformLabelDraws_probability (coordinates : Finset ℕ) :
    IsProbabilityMeasure (uniformLabelDraws coordinates) := by
  let (_ : ↥coordinates) : IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; norm_num⟩
  unfold uniformLabelDraws
  infer_instance

def sieveSample (coordinates : Finset ℕ) (sample : ↥coordinates → ℝ) (prime : ℕ) : ℝ :=
  if member : prime ∈ coordinates then sample ⟨prime, member⟩ else 0

private theorem measurable_sieveSample (coordinates : Finset ℕ) (prime : ℕ) :
    Measurable (fun sample => sieveSample coordinates sample prime) := by
  by_cases member : prime ∈ coordinates
  · simpa [sieveSample, member] using (measurable_pi_apply (⟨prime, member⟩ : ↥coordinates) :
      Measurable (fun sample : ↥coordinates → ℝ => sample ⟨prime, member⟩))
  · simp [sieveSample, member]

private theorem measurable_physicalLabel (coordinates : Finset ℕ) (length : ℝ) (prime : ℕ) :
    Measurable (fun sample => ordinaryPhysicalLabel length (sieveSample coordinates sample) prime) := by
  unfold ordinaryPhysicalLabel
  have sample := measurable_sieveSample coordinates prime
  fun_prop

private theorem measurable_labelSum (coordinates : Finset ℕ) (length : ℝ) (selected : List ℕ) :
    Measurable (fun sample =>
      (selected.map (ordinaryPhysicalLabel length (sieveSample coordinates sample))).sum) := by
  induction selected with
  | nil => simp
  | cons prime remaining ih =>
    simp only [List.map_cons, List.sum_cons]
    have h := (measurable_physicalLabel coordinates length prime).add ih
    exact h

theorem measurable_sampledRosserPass (coordinates : Finset ℕ) (length level : ℝ)
    (selected : List ℕ) (prime : ℕ) :
    MeasurableSet {sample |
      actualLabelPass (ordinaryPhysicalLabel length (sieveSample coordinates sample))
        level selected prime = true} := by
  have expression :=
    (measurable_labelSum coordinates length selected).add
      ((measurable_physicalLabel coordinates length prime).const_mul 3)
  simpa only [actualLabelPass, decide_eq_true_eq, Pi.add_apply] using
    measurableSet_lt expression measurable_const

/-- Actual uniformly sampled Rosser weights, for each fixed complementary integer. -/
def averagedRosserBounds (coordinates : Finset ℕ) (length level : ℝ) (primes : List ℕ)
    (complement : ℕ) : ℝ × ℝ :=
  ((∫ sample, (rosserMass (primeDivisibility complement)
       (actualLabelPass (ordinaryPhysicalLabel length (sieveSample coordinates sample)) level) primes []).2
       ∂uniformLabelDraws coordinates),
   (∫ sample, (rosserMass (primeDivisibility complement)
       (actualLabelPass (ordinaryPhysicalLabel length (sieveSample coordinates sample)) level) primes []).1
       ∂uniformLabelDraws coordinates))

theorem averagedRosser_sandwich (coordinates : Finset ℕ) (length level : ℝ)
    (primes : List ℕ) (complement : ℕ) :
    (averagedRosserBounds coordinates length level primes complement).1 ≤
      (if ∀ p ∈ primes, ¬p ∣ complement then 1 else 0) ∧
      (if ∀ p ∈ primes, ¬p ∣ complement then 1 else 0) ≤
        (averagedRosserBounds coordinates length level primes complement).2 := by
  classical
  let μ := uniformLabelDraws coordinates
  letI : IsProbabilityMeasure μ := uniformLabelDraws_probability coordinates
  let passes sample := actualLabelPass
    (ordinaryPhysicalLabel length (sieveSample coordinates sample)) level
  obtain ⟨upperIntegrable, lowerIntegrable⟩ :=
    integrable_rosserMass μ (primeDivisibility complement) passes
      (measurable_sampledRosserPass coordinates length level) primes []
  have bound (sample : ↥coordinates → ℝ) := actualRosser_sandwich complement primes
    (ordinaryPhysicalLabel length (sieveSample coordinates sample)) level
  have lower := integral_mono lowerIntegrable (integrable_const
    (if ∀ p ∈ primes, ¬p ∣ complement then (1 : ℝ) else 0)) (fun sample => (bound sample).1)
  have upper := integral_mono (integrable_const
    (if ∀ p ∈ primes, ¬p ∣ complement then (1 : ℝ) else 0)) upperIntegrable (fun sample => (bound sample).2)
  constructor
  · simpa [averagedRosserBounds, μ, passes, integral_const] using lower
  · simpa [averagedRosserBounds, μ, passes, integral_const] using upper

#print axioms uniformLabelDraws_probability
#print axioms averagedRosser_sandwich

end

end UnifiedSievePilot
