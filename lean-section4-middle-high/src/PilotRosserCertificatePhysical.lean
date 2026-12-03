import PilotRosserCertificateActual
import PilotRosserCertificateRecursion

namespace UnifiedSievePilot

noncomputable section

open MeasureTheory

private theorem actualLabelPass_scale (label : ℕ → ℝ) (level scale : ℝ)
    (scalePositive : 0 < scale) :
    actualLabelPass (fun p => scale * label p) (scale * level) = actualLabelPass label level := by
  funext selected p
  have sumScale : (selected.map fun q => scale * label q).sum =
      scale * (selected.map label).sum := by
    induction selected with
    | nil => simp
    | cons head tail ih => simp [ih, mul_add]
  have scaleThree : 3 * (scale * label p) = scale * (3 * label p) := by ring
  simp only [actualLabelPass, sumScale, scaleThree, ← mul_add,
    mul_lt_mul_iff_of_pos_left scalePositive]

private theorem rootPrimeDensity_tail_nonnegative (cap : ℕ) :
    0 ≤ sieveProduct rootPrimeDensity (rootPrimes cap).reverse := by
  have nonnegative (primes : List ℕ) (large : ∀ p ∈ primes, 2 < p) :
      0 ≤ sieveProduct rootPrimeDensity primes := by
    induction primes with
    | nil => norm_num [sieveProduct]
    | cons p ps ih =>
      have headLarge : (2 : ℝ) < (p : ℝ) := by exact_mod_cast large p (by simp)
      have positive : 0 < (p : ℝ) - 1 := by linarith
      have less : rootPrimeDensity p ≤ 1 := by
        rw [rootPrimeDensity, div_le_iff₀ positive]
        linarith
      exact mul_nonneg (sub_nonneg.mpr less) (ih fun q member => large q (List.mem_cons_of_mem _ member))
  apply nonnegative
  intro p member
  have witness : 7 < p ∧ p.Prime := by
    simpa [rootPrimes] using (List.mem_filter.mp (List.mem_reverse.mp member)).2
  omega

/-- Restore the physical logarithmic units and identify the certified root
with the lower Rosser recursion in the manuscript. -/
theorem pilotActualRootAt_mul_euler {length : ℝ} (lengthPositive : 0 < length) (sample : ℕ → ℝ) :
    let primes := rootPrimes (ordinaryPilotRootCap (Real.exp ((3 / 32 : ℝ) * length)))
    pilotActualRootAt length sample * sieveProduct rootPrimeDensity primes.reverse =
      (rosserMass rootPrimeDensity
        (actualLabelPass (ordinaryPhysicalLabel length sample) ((19 / 40 : ℝ) * length))
        primes.reverse []).2 := by
  dsimp only
  let cap := ordinaryPilotRootCap (Real.exp ((3 / 32 : ℝ) * length))
  let denominator : ℝ := (32 * rootPrimeProduct (rootPrimes cap) : ℕ)
  have capRegime : cap = 73 ∨ cap = 79 := by unfold cap ordinaryPilotRootCap; split <;> simp
  have denominatorPositive : 0 < denominator := by
    have integerPositive : 0 < 32 * rootPrimeProduct (rootPrimes cap) := by
      rcases capRegime with same | same
      · rw [same, pilotRootPrimes73]; decide +kernel
      · rw [same, pilotRootPrimes79]; decide +kernel
    exact Nat.cast_pos.mpr integerPositive
  let scale := denominator / length
  let label := ordinaryPhysicalLabel length sample
  have scalePositive : 0 < scale := div_pos denominatorPositive lengthPositive
  have same (p : ℕ) : denominator * (label p / length) = scale * label p := by
    unfold scale
    ring
  have level : (19 : ℝ) * denominator / 40 = scale * ((19 / 40 : ℝ) * length) := by
    unfold scale
    field_simp [lengthPositive.ne']
  have certificate := rootNormalizedPrincipal_mul_euler cap (fun p => scale * label p)
  change rootNormalizedPrincipal cap (fun p => denominator * (label p / length)) * _ = _
  change _ = (rosserMass rootPrimeDensity
    (actualLabelPass label ((19 / 40 : ℝ) * length)) (rootPrimes cap).reverse []).2
  simp_rw [same]
  rw [← actualLabelPass_scale label _ scale scalePositive, ← level]
  exact certificate

/-- For the physical lower Rosser density, averaging over the label draws
preserves the normalized numerical lower bound. -/
theorem pilotPhysicalRoot_average_ge {sampleSpace : Type*} [MeasurableSpace sampleSpace]
    {μ : Measure sampleSpace} [IsProbabilityMeasure μ] {length : ℝ}
    (left : (4643 / 100 : ℝ) ≤ length) (right : length ≤ (4667 / 100 : ℝ))
    (sample : sampleSpace → ℕ → ℝ)
    (sampleMeasurable : ∀ p, Measurable (fun x => sample x p))
    (sampleBounds : ∀ᵐ x ∂μ, ∀ p, 0 ≤ sample x p ∧ sample x p ≤ 1) :
    let primes := rootPrimes (ordinaryPilotRootCap (Real.exp ((3 / 32 : ℝ) * length)))
    (999789 : ℝ) / 1000000 * sieveProduct rootPrimeDensity primes.reverse ≤
      ∫ x, (rosserMass rootPrimeDensity
        (actualLabelPass (ordinaryPhysicalLabel length (sample x)) ((19 / 40 : ℝ) * length))
        primes.reverse []).2 ∂μ := by
  have lengthPositive : 0 < length := by linarith
  dsimp only
  simp_rw [← pilotActualRootAt_mul_euler lengthPositive]
  rw [integral_mul_const]
  exact mul_le_mul_of_nonneg_right
    (pilotActualRoot_average_ge left right sample sampleMeasurable sampleBounds)
    (rootPrimeDensity_tail_nonnegative _)

#print axioms pilotActualRootAt_mul_euler
#print axioms pilotPhysicalRoot_average_ge

end

end UnifiedSievePilot
