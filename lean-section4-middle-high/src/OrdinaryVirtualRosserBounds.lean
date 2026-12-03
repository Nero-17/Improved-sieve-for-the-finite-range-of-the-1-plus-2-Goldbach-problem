import OrdinaryVirtualRosserAverage

namespace UnifiedSievePilot

open Finset MeasureTheory Set Real
open ChenSections.LowerSwitchedProofCharacters (modulus)
open ChenSections.LowerSwitchedProofDeletion (upperCoefficient)
open scoped Classical

noncomputable section

theorem ordinarySieveProduct_eq_prod {α : Type*} (density : α → ℝ) (primes : List α) :
    sieveProduct density primes = (primes.map fun p => 1 - density p).prod := by
  induction primes with
  | nil => rfl
  | cons p remaining ih => simp [sieveProduct, ih]

theorem ordinarySieveProduct_sort (density : ℕ → ℝ) (primes : Finset ℕ) :
    sieveProduct density (primes.sort (· ≥ ·)) = ∏ p ∈ primes, (1 - density p) := by
  rw [ordinarySieveProduct_eq_prod, ← List.prod_toFinset _ (Finset.sort_nodup _ _)]
  have sorted : (primes.sort (· ≥ ·)).toFinset = primes := by ext p; exact List.mem_toFinset.trans (mem_sort _)
  rw [sorted]

/-- The lower and upper virtual averages bound the product of the
local survival factors, even when some coordinates are virtual. -/
theorem ordinaryVirtualRosserAveragedWeight_sandwich (N complement : ℕ) (active : Finset ℕ)
    (level : ℝ) :
    ordinaryVirtualRosserAveragedWeight N complement active .lower level ≤
        (∏ p ∈ ordinarySpectrumHead ∪ ordinaryPilotTail N, (1 - ordinaryVirtualHit active complement p)) ∧
    (∏ p ∈ ordinarySpectrumHead ∪ ordinaryPilotTail N, (1 - ordinaryVirtualHit active complement p)) ≤
        ordinaryVirtualRosserAveragedWeight N complement active .upper level := by
  let tail := ordinaryPilotTail N
  let density := ordinaryVirtualHit active complement
  let μ := uniformLabelDraws tail
  let _ : IsProbabilityMeasure μ := uniformLabelDraws_probability tail
  let passes sample := actualLabelPass (ordinaryPhysicalLabel (log (N : ℝ)) (sieveSample tail sample)) level
  let primes := tail.sort (· ≥ ·)
  have integrable := integrable_rosserMass μ density passes (measurable_sampledRosserPass tail (log (N : ℝ)) level) primes []
  have point (sample : ↥tail → ℝ) := rosserSandwich density
    (ordinaryVirtualHit_nonneg active complement) (ordinaryVirtualHit_le_one active complement) (passes sample) primes []
  have lower := integral_mono integrable.2 (integrable_const (sieveProduct density primes)) (fun sample => (point sample).1)
  have upper := integral_mono (integrable_const (sieveProduct density primes)) integrable.1 (fun sample => (point sample).2)
  have univ : μ.real Set.univ = 1 := by simp
  simp only [integral_const, univ, one_smul] at lower upper
  have headNonnegative : 0 ≤ ∏ p ∈ ordinarySpectrumHead, (1 - density p) :=
    prod_nonneg (fun p _ => sub_nonneg.mpr (ordinaryVirtualHit_le_one active complement p))
  have separates : Disjoint ordinarySpectrumHead tail := by
    rw [Finset.disjoint_left]
    intro p h t
    exact (not_lt_of_ge (ordinaryPilotHead_prime h).2.2) (ordinaryPilotTail_prime t).1
  change _ ≤ ∏ p ∈ ordinarySpectrumHead ∪ tail, (1 - density p) ∧
    (∏ p ∈ ordinarySpectrumHead ∪ tail, (1 - density p)) ≤ _
  rw [Finset.prod_union separates, ← ordinarySieveProduct_sort density tail]
  exact ⟨mul_le_mul_of_nonneg_left lower headNonnegative, mul_le_mul_of_nonneg_left upper headNonnegative⟩

/-- The empty conductor is exactly the virtual average with all sieve
coordinates given their full principal densities. -/
theorem ordinaryVirtualRosserAveragedWeight_empty_eq {N : ℕ} (positive : 0 < N)
    (left : (4643 / 100 : ℝ) ≤ log (N : ℝ)) (right : log (N : ℝ) ≤ 4667 / 100)
    (complement : ℕ) (parity : OrdinaryParity) (level : ℝ) :
    ordinaryVirtualRosserAveragedWeight N complement ∅ parity level =
      upperCoefficient (ordinaryCRTAvgCoefficient (ordinaryPilotTail N) parity (log (N : ℝ))
        (level / log (N : ℝ))) (ordinarySpectrumHead ∪ ordinaryPilotTail N) ∅ := by
  rw [ordinaryVirtualRosserAveragedWeight_eq positive left right complement ∅ parity level]
  simp [upperCoefficient, modulus]

#print axioms ordinaryVirtualRosserAveragedWeight_sandwich
#print axioms ordinaryVirtualRosserAveragedWeight_empty_eq

end
end UnifiedSievePilot
