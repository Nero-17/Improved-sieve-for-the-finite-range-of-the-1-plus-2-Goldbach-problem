import PilotRosserCertificateBounds
import OrdinaryRootTransport
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

namespace UnifiedSievePilot

noncomputable section

open MeasureTheory

def pilotActualRootAt (length : ℝ) (sample : ℕ → ℝ) : ℝ :=
  let cap := ordinaryPilotRootCap (Real.exp ((3 / 32 : ℝ) * length))
  let denominator : ℝ := (32 * rootPrimeProduct (rootPrimes cap) : ℕ)
  rootNormalizedPrincipal cap fun p => denominator * (ordinaryPhysicalLabel length sample p / length)

/-- Uniform normalized lower bound for the actual finite root, at every
choice of labels in the physical prime boxes. -/
theorem pilotActualRootAt_gt {length : ℝ}
    (left : (4643 / 100 : ℝ) ≤ length) (right : length ≤ (4667 / 100 : ℝ))
    (sample : ℕ → ℝ) (sampleBounds : ∀ p, 0 ≤ sample p ∧ sample p ≤ 1) :
    (999789 : ℝ) / 1000000 < pilotActualRootAt length sample := by
  let cutoff := Real.exp ((3 / 32 : ℝ) * length)
  let cap := ordinaryPilotRootCap cutoff
  let denominator : ℝ := (32 * rootPrimeProduct (rootPrimes cap) : ℕ)
  have regime : cap = 73 ∨ cap = 79 := by
    dsimp [cap, ordinaryPilotRootCap]
    split <;> simp
  have denominatorPositive : 0 < denominator := by
    have integerPositive : 0 < 32 * rootPrimeProduct (rootPrimes cap) := by
      rcases regime with same | same
      · rw [same, pilotRootPrimes73]; decide +kernel
      · rw [same, pilotRootPrimes79]; decide +kernel
    exact Nat.cast_pos.mpr integerPositive
  change _ < rootNormalizedPrincipal cap _
  apply pilotRootDensity_le_realRosser regime
  · intro item member
    have endpoints := ordinaryPilotRootCorner_bounds left right sample item member
      (sampleBounds item.prime).1 (sampleBounds item.prime).2
    change (item.lower : ℝ) ≤ denominator * (ordinaryPhysicalLabel length sample item.prime / length)
    rw [mul_comm denominator]
    exact (div_le_iff₀ denominatorPositive).mp endpoints.1
  · intro item member
    have endpoints := ordinaryPilotRootCorner_bounds left right sample item member
      (sampleBounds item.prime).1 (sampleBounds item.prime).2
    change denominator * (ordinaryPhysicalLabel length sample item.prime / length) ≤ (item.upper : ℝ)
    rw [mul_comm denominator]
    exact (le_div_iff₀ denominatorPositive).mp endpoints.2

private theorem measurable_root_acceptance {sampleSpace : Type*} [MeasurableSpace sampleSpace]
    (labels : sampleSpace → ℕ → ℝ) (labelMeasurable : ∀ p, Measurable (fun x => labels x p))
    (level : ℝ) (word : List ℕ) :
    ∀ (position : ℕ) (total : sampleSpace → ℝ), Measurable total →
      MeasurableSet {x | ordinaryRosserPassesFrom .lower (labels x) level position (total x) word} := by
  induction word with
  | nil => intro position total meas; simp [ordinaryRosserPassesFrom]
  | cons p tail ih =>
    intro position total meas
    have step := ih (position + 1) (fun x => total x + labels x p) (meas.add (labelMeasurable p))
    by_cases tested : OrdinaryParity.lower.tested position
    · simpa [ordinaryRosserPassesFrom, tested, Set.ofPred_and] using
        (measurableSet_lt (meas.add (measurable_const.mul (labelMeasurable p)))
          measurable_const).inter step
    · simpa [ordinaryRosserPassesFrom, tested] using step

private theorem integrable_rootActualWord_mass {sampleSpace : Type*} [MeasurableSpace sampleSpace]
    {μ : Measure sampleSpace} [IsFiniteMeasure μ] (denominator : ℕ)
    (labels : sampleSpace → ℕ → ℝ) (labelMeasurable : ∀ p, Measurable (fun x => labels x p))
    (word : RootWord) :
    Integrable (fun x => rootActualWordMass denominator (labels x) word) μ := by
  classical
  let accepted : Set sampleSpace :=
    {x | ordinaryRosserPasses .lower (labels x) ((19 : ℝ) * denominator / 40)
      (word.selected.map RootCorner.prime)}
  let weight : ℝ :=
    if word.selected.length % 2 = 0 then (word.omittedWeight : ℝ) else -(word.omittedWeight : ℝ)
  have measured : MeasurableSet accepted := by
    exact measurable_root_acceptance labels labelMeasurable _ _ 1 (fun _ => 0) measurable_const
  have indicator := (integrable_const weight (μ := μ)).indicator measured
  have same : accepted.indicator (fun _ => weight) =
      fun x => rootActualWordMass denominator (labels x) word := by
    funext x
    by_cases passes : x ∈ accepted
    · rw [Set.indicator_of_mem passes]
      exact (if_pos passes).symm
    · rw [Set.indicator_of_notMem passes]
      exact (if_neg passes).symm
  exact same ▸ indicator

private theorem integrable_sampled_root {sampleSpace : Type*} [MeasurableSpace sampleSpace]
    {μ : Measure sampleSpace} [IsFiniteMeasure μ] (length : ℝ)
    (sample : sampleSpace → ℕ → ℝ)
    (sampleMeasurable : ∀ p, Measurable (fun x => sample x p)) :
    Integrable (fun x => pilotActualRootAt length (sample x)) μ := by
  let cap := ordinaryPilotRootCap (Real.exp ((3 / 32 : ℝ) * length))
  let primes := rootPrimes cap
  let denominator := 32 * rootPrimeProduct primes
  let labels := fun x p => (denominator : ℝ) * (ordinaryPhysicalLabel length (sample x) p / length)
  have labelMeasurable (p : ℕ) : Measurable (fun x => labels x p) := by
    have coordinate := sampleMeasurable p
    dsimp [labels, ordinaryPhysicalLabel]
    fun_prop
  have summed (words : List RootWord) :
      Integrable (fun x => (words.map (rootActualWordMass denominator (labels x))).sum) μ := by
    induction words with
    | nil => simp
    | cons head tail ih =>
      simpa only [List.map_cons, List.sum_cons, Pi.add_def] using
        (integrable_rootActualWord_mass denominator labels labelMeasurable head).add ih
  exact (summed (rootWords (rootCorners primes 1).reverse)).div_const
    (rootVolumeNumerator primes : ℝ)

/-- The physical finite root has the same normalized lower bound after
averaging. This applies in particular to independent uniform coordinates. -/
theorem pilotActualRoot_average_ge {sampleSpace : Type*} [MeasurableSpace sampleSpace]
    {μ : Measure sampleSpace} [IsProbabilityMeasure μ] {length : ℝ}
    (left : (4643 / 100 : ℝ) ≤ length) (right : length ≤ (4667 / 100 : ℝ))
    (sample : sampleSpace → ℕ → ℝ)
    (sampleMeasurable : ∀ p, Measurable (fun x => sample x p))
    (sampleBounds : ∀ᵐ x ∂μ, ∀ p, 0 ≤ sample x p ∧ sample x p ≤ 1) :
    (999789 : ℝ) / 1000000 ≤ ∫ x, pilotActualRootAt length (sample x) ∂μ := by
  have actual := integrable_sampled_root (μ := μ) length sample sampleMeasurable
  have uniform : ∀ᵐ x ∂μ,
      (999789 : ℝ) / 1000000 ≤ pilotActualRootAt length (sample x) :=
    sampleBounds.mono (fun x bounded => (pilotActualRootAt_gt left right (sample x) bounded).le)
  simpa using integral_mono_ae (integrable_const ((999789 : ℝ) / 1000000)) actual uniform

#print axioms pilotActualRootAt_gt
#print axioms pilotActualRoot_average_ge

end

end UnifiedSievePilot
