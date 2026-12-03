import PilotRosserCertificatePhysical
import RosserAverage
import RosserMissingPrimes

namespace UnifiedSievePilot

open MeasureTheory

noncomputable section

def ordinaryLocalDensity (N p : ℕ) : ℝ :=
  if 2 < p ∧ ¬ p ∣ N then rootPrimeDensity p else 0

private def undeletedLocalDensity (p : ℕ) : ℝ :=
  if 2 < p then rootPrimeDensity p else 0

private theorem rootPrimeDensity_bounds {p : ℕ} (above : 2 < p) :
    0 ≤ rootPrimeDensity p ∧ rootPrimeDensity p < 1 := by
  have realAbove : (2 : ℝ) < p := by exact_mod_cast above
  have denominator : 0 < (p : ℝ) - 1 := by linarith
  unfold rootPrimeDensity
  exact ⟨div_nonneg zero_le_one denominator.le, (div_lt_one denominator).mpr (by linarith)⟩

private theorem ordinaryLocalDensity_nonnegative (N p : ℕ) : 0 ≤ ordinaryLocalDensity N p := by
  unfold ordinaryLocalDensity
  split
  · rename_i member
    exact (rootPrimeDensity_bounds member.1).1
  · rfl

private theorem ordinaryLocalDensity_le (N p : ℕ) : ordinaryLocalDensity N p ≤ undeletedLocalDensity p := by
  by_cases above : 2 < p
  · by_cases divisor : p ∣ N
    · simpa [ordinaryLocalDensity, undeletedLocalDensity, above, divisor] using (rootPrimeDensity_bounds above).1
    · simp [ordinaryLocalDensity, undeletedLocalDensity, above, divisor]
  · simp [ordinaryLocalDensity, undeletedLocalDensity, above]

private theorem undeletedLocalDensity_belowOne (p : ℕ) : undeletedLocalDensity p < 1 := by
  by_cases above : 2 < p
  · simpa [undeletedLocalDensity, above] using (rootPrimeDensity_bounds above).2
  · simp [undeletedLocalDensity, above]

theorem rosser_and_sieve_density_congr {α : Type*} {g h : α → ℝ} (passes : List α → α → Bool)
    (primes : List α) (equal : ∀ p ∈ primes, g p = h p) :
    sieveProduct g primes = sieveProduct h primes ∧
      ∀ selected, rosserMass g passes primes selected = rosserMass h passes primes selected := by
  induction primes with
  | nil => simp [sieveProduct, rosserMass]
  | cons p ps ih =>
    have atHead := equal p (by simp)
    obtain ⟨atTail, sameState⟩ := ih fun q member => equal q (List.mem_cons_of_mem p member)
    constructor
    · simp [sieveProduct, atHead, atTail]
    · intro selected
      simp only [rosserMass, atHead, sameState]

/-- Deleting local densities at the actual prime factors of N keeps the
certified unmarked principal term above the same normalized threshold. -/
theorem pilotPhysicalRoot_deleted_at {N : ℕ} {length : ℝ}
    (left : 46.43 ≤ length) (right : length ≤ 46.67)
    (sample : ℕ → ℝ) (sampleBounds : ∀ p, 0 ≤ sample p ∧ sample p ≤ 1) :
    let primes := (rootPrimes (ordinaryPilotRootCap (Real.exp ((3 / 32 : ℝ) * length)))).reverse
    (999789 : ℝ) / 1000000 * sieveProduct (ordinaryLocalDensity N) primes ≤
      (rosserMass (ordinaryLocalDensity N)
        (actualLabelPass (ordinaryPhysicalLabel length sample) (ordinaryUnmarkedLevel length))
        primes []).2 := by
  intro primes
  have lengthPositive : 0 < length := by linarith
  let passes := actualLabelPass (ordinaryPhysicalLabel length sample) (ordinaryUnmarkedLevel length)
  have physical := pilotActualRootAt_mul_euler lengthPositive sample
  dsimp only at physical
  change pilotActualRootAt length sample * sieveProduct rootPrimeDensity primes =
    (rosserMass rootPrimeDensity passes primes []).2 at physical
  have densityEqual (p : ℕ) (member : p ∈ primes) : undeletedLocalDensity p = rootPrimeDensity p := by
    have witness : 7 < p ∧ p.Prime := by
      simpa [rootPrimes] using (List.mem_filter.mp (List.mem_reverse.mp member)).2
    exact if_pos (by have := witness.1; omega)
  obtain ⟨productEqual, stateEqual⟩ := rosser_and_sieve_density_congr passes primes densityEqual
  have productPositive : 0 < sieveProduct undeletedLocalDensity primes :=
    sieveProduct_pos fun p _ => undeletedLocalDensity_belowOne p
  have rootComparison :
      (999789 : ℝ) / 1000000 ≤
        (rosserMass undeletedLocalDensity passes primes []).2 / sieveProduct undeletedLocalDensity primes := by
    apply (le_div_iff₀ productPositive).mpr
    rw [productEqual, stateEqual, ← physical]
    exact mul_le_mul_of_nonneg_right
      (pilotActualRootAt_gt (by linarith only [left]) (by linarith only [right]) sample sampleBounds).le
      (productEqual ▸ productPositive).le
  have truePositive : 0 < sieveProduct (ordinaryLocalDensity N) primes :=
    sieveProduct_pos fun p _ => (ordinaryLocalDensity_le N p).trans_lt (undeletedLocalDensity_belowOne p)
  apply (le_div_iff₀ truePositive).mp
  exact rootComparison.trans (lowerRosser_normalized_anti
    (ordinaryLocalDensity_nonnegative N) (ordinaryLocalDensity_le N) undeletedLocalDensity_belowOne passes primes [])

theorem pilotPhysicalRoot_deleted_average_ge {N : ℕ} {length : ℝ}
    (left : 46.43 ≤ length) (right : length ≤ 46.67) (coordinates : Finset ℕ)
    (sampleBounds : ∀ᵐ x ∂uniformLabelDraws coordinates, ∀ p,
      0 ≤ sieveSample coordinates x p ∧ sieveSample coordinates x p ≤ 1) :
    let primes := (rootPrimes (ordinaryPilotRootCap (Real.exp ((3 / 32 : ℝ) * length)))).reverse
    (999789 : ℝ) / 1000000 * sieveProduct (ordinaryLocalDensity N) primes ≤
      ∫ x, (rosserMass (ordinaryLocalDensity N)
        (actualLabelPass (ordinaryPhysicalLabel length (sieveSample coordinates x))
          (ordinaryUnmarkedLevel length)) primes []).2 ∂uniformLabelDraws coordinates := by
  intro primes
  let μ := uniformLabelDraws coordinates
  letI : IsProbabilityMeasure μ := uniformLabelDraws_probability coordinates
  let passes sample := actualLabelPass (ordinaryPhysicalLabel length (sieveSample coordinates sample))
    (ordinaryUnmarkedLevel length)
  have integrable := (integrable_rosserMass μ (ordinaryLocalDensity N) passes
    (measurable_sampledRosserPass coordinates length (ordinaryUnmarkedLevel length)) primes []).2
  have comparison := integral_mono_ae
    (integrable_const ((999789 : ℝ) / 1000000 * sieveProduct (ordinaryLocalDensity N) primes))
    integrable (sampleBounds.mono (fun x bounds =>
      pilotPhysicalRoot_deleted_at (N := N) left right (sieveSample coordinates x) bounds))
  simpa [μ, passes, integral_const] using comparison

#print axioms pilotPhysicalRoot_deleted_at
#print axioms pilotPhysicalRoot_deleted_average_ge

end

end UnifiedSievePilot
