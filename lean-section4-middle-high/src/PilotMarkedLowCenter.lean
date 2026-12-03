import PilotMarkedProjectedSpectrum
import PilotMarkedLowPrincipalActual
import OrdinaryPilotVirtualNormalization
import OrdinaryVirtualMarkedTransport

namespace UnifiedSievePilot

open Finset MeasureTheory Real
open ChenSections
open ChenSections.LowerSwitchedProofCharacters (modulus)
open ChenSections.LowerSwitchedProofDeletion (upperCoefficient)
open scoped BigOperators Classical

noncomputable section

def pilotLowRosserPrincipal (number mark : ℕ) : ℝ :=
  let length := log (number : ℝ)
  let tail := ordinaryPilotTail number
  ∫ sample, (rosserMass rootPrimeDensity
    (actualLabelPass (ordinaryPhysicalLabel length (sieveSample tail sample)) (ordinaryMarkedLevel length mark))
    (tail.sort (· ≥ ·)) []).1 ∂uniformLabelDraws tail

theorem ordinaryRosserMass_congr_density {α : Type*} (g h : α → ℝ)
    (test : List α → α → Bool) (primes selected : List α)
    (same : ∀ p ∈ primes, g p = h p) :
    rosserMass g test primes selected = rosserMass h test primes selected := by
  induction primes generalizing selected with
  | nil => rfl
  | cons p ps ih =>
    have head := same p (by simp)
    have tail (q : α) (member : q ∈ ps) := same q (List.mem_cons_of_mem _ member)
    simp only [rosserMass, head, ih selected tail, ih (p :: selected) tail]

theorem pilotLowCoefficient_at_empty {number mark : ℕ} (numberPositive : 0 < number)
    (left : (4643 / 100 : ℝ) ≤ log (number : ℝ)) (right : log (number : ℝ) ≤ (4667 / 100 : ℝ)) :
    upperCoefficient (pilotLowCoefficient number mark) (pilotLowEligible number) ∅ =
      (5 / 16 : ℝ) * pilotLowRosserPrincipal number mark := by
  let length := log (number : ℝ)
  let tail := ordinaryPilotTail number
  let level := ordinaryMarkedLevel length mark
  have virtual := ordinaryVirtualRosserAveragedWeight_eq numberPositive left right 0 ∅ .upper level
  dsimp only at virtual
  simp only [Finset.inter_empty, modulus, Finset.prod_empty, Nat.totient_one,
    Nat.cast_one, one_dvd, ite_true, mul_one] at virtual
  unfold upperCoefficient
  simp only [Finset.empty_subset, ite_true]
  change (∑ d ∈ (ordinarySpectrumHead ∪ tail).powerset,
      ordinaryCRTAvgCoefficient tail .upper length (level / length) d) =
    (5 / 16 : ℝ) * pilotLowRosserPrincipal number mark
  rw [← virtual]
  unfold ordinaryVirtualRosserAveragedWeight pilotLowRosserPrincipal
  dsimp only
  have hits (p : ℕ) (above : 2 < p) :
      ordinaryVirtualHit (∅ : Finset ℕ) 0 p = rootPrimeDensity p := by
    simp [ordinaryVirtualHit, above, ordinaryPrimeDensity, rootPrimeDensity]
  have head :
      (∏ p ∈ ordinarySpectrumHead, (1 - ordinaryVirtualHit (∅ : Finset ℕ) 0 p)) = (5 / 16 : ℝ) := by
    rw [← ordinaryPilotFullHeadVolume]
    exact Finset.prod_congr rfl (fun p member => congrArg (1 - ·) (hits p (ordinaryPilotHead_prime member).2.1))
  rw [head]
  congr 1
  apply integral_congr_ae
  exact ae_of_all _ fun sample => by
    have agrees : ∀ p ∈ tail.sort (· ≥ ·),
        ordinaryVirtualHit (∅ : Finset ℕ) 0 p = rootPrimeDensity p :=
      fun p member => hits p ((show 2 < 7 by decide).trans (ordinaryPilotTail_prime ((Finset.mem_sort _).mp member)).1)
    change (rosserMass (ordinaryVirtualHit ∅ 0)
      (actualLabelPass (ordinaryPhysicalLabel length (sieveSample tail sample)) level)
      (tail.sort (· ≥ ·)) []).1 = (rosserMass rootPrimeDensity
      (actualLabelPass (ordinaryPhysicalLabel length (sieveSample tail sample)) level)
      (tail.sort (· ≥ ·)) []).1
    rw [ordinaryRosserMass_congr_density _ _ _ _ _ agrees]

theorem pilotLowProjectedCenter_re {number mark : ℕ} (numberPositive : 0 < number)
    (left : (4643 / 100 : ℝ) ≤ log (number : ℝ)) (right : log (number : ℝ) ≤ (4667 / 100 : ℝ))
    (prime : mark.Prime) :
    (ordinaryVirtualMarkedProjectedCenter number mark (pilotLowEligible number) (pilotLowActive number)
      (pilotLowCoefficient number mark)).re =
      ((number : ℝ) / 6) * (5 / 16 : ℝ) * (1 / ((mark : ℝ) - 1)) * pilotLowRosserPrincipal number mark := by
  have activePrime (p : ℕ) (member : p ∈ pilotLowActive number) :
      p.Prime := (pilotLowEligible_supported number (mem_filter.mp member).1).1
  rw [ordinaryVirtualMarkedProjectedCenter_eq number mark _ _ activePrime, pilotLowCoefficient_at_empty numberPositive left right]
  rw [Nat.totient_prime prime]
  have markOne : 1 ≤ mark := prime.one_lt.le
  have native :
      (((5 / 16 : ℝ) * pilotLowRosserPrincipal number mark : ℝ) : ℂ) *
        ((number : ℂ) / 6 / ((mark - 1 : ℕ) : ℂ)) =
      (((number : ℝ) / 6 * (5 / 16 : ℝ) * (1 / ((mark : ℝ) - 1)) * pilotLowRosserPrincipal number mark : ℝ) : ℂ) := by
    push_cast [Nat.cast_sub markOne]
    ring
  rw [native, Complex.ofReal_re]

private theorem pilotLowPrincipal_center_sum_eq {number : ℕ} (positive : 0 < number)
    (left : (4643 / 100 : ℝ) ≤ log (number : ℝ)) (right : log (number : ℝ) ≤ (4667 / 100 : ℝ))
    (marks : Finset ℕ) (prime : ∀ mark ∈ marks, mark.Prime) :
    (∑ mark ∈ marks,
      (ordinaryVirtualMarkedProjectedCenter number mark (pilotLowEligible number) (pilotLowActive number)
        (pilotLowCoefficient number mark)).re) / 2 =
      pilotLowPrincipalCharge number marks (ordinaryPilotTail number) * pilotFullOrdinaryScale number := by
  let cap := ordinaryPilotRootCap (exp ((3 / 32 : ℝ) * log (number : ℝ)))
  let common : ℝ := rootPrimeProduct (rootPrimes cap)
  let volume : ℝ := rootVolumeNumerator (rootPrimes cap)
  have commonNonzero : common ≠ 0 := Nat.cast_ne_zero.mpr (ordinaryPilotRootPrimeProduct_pos cap).ne'
  have volumeNonzero : volume ≠ 0 := by
    have regime : cap = 73 ∨ cap = 79 := by unfold cap ordinaryPilotRootCap; split <;> simp
    have value : 0 < rootVolumeNumerator (rootPrimes cap) := by
      rcases regime with same | same
      · rw [same, pilotRootPrimes73]; decide +kernel
      · rw [same, pilotRootPrimes79]; decide +kernel
    exact Nat.cast_ne_zero.mpr value.ne'
  have term (q : ℕ) (member : q ∈ marks) :=
    pilotLowProjectedCenter_re positive left right (prime q member)
  have asSum :
      (∑ mark ∈ marks,
        (ordinaryVirtualMarkedProjectedCenter number mark (pilotLowEligible number) (pilotLowActive number)
          (pilotLowCoefficient number mark)).re) =
        ((number : ℝ) / 6) * (5 / 16 : ℝ) *
          ∑ mark ∈ marks, (1 / ((mark : ℝ) - 1)) * pilotLowRosserPrincipal number mark := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun q member => (term q member).trans (by ring))
  have sameTail := ordinaryPilotTail_eq_physical positive left right
  rw [asSum]
  unfold pilotLowPrincipalCharge pilotFullOrdinaryScale
  dsimp only
  rw [← sameTail]
  change _ = (common / (2 * volume) *
    (∑ mark ∈ marks, (1 / ((mark : ℝ) - 1)) * pilotLowRosserPrincipal number mark)) *
      ((number : ℝ) / 6 * ((5 / 16 : ℝ) * (volume / common)))
  field_simp [volumeNonzero, commonNonzero] <;> ring

theorem pilotLowCenter_sum_upper {number : ℕ} (positive : 0 < number)
    (left : (4643 / 100 : ℝ) ≤ log (number : ℝ)) (right : log (number : ℝ) ≤ (4667 / 100 : ℝ))
    (marks : Finset ℕ)
    (support : ∀ mark ∈ marks, mark.Prime ∧ exp ((3 / 32 : ℝ) * log (number : ℝ)) < (mark : ℝ) ∧
      (mark : ℝ) ≤ exp ((21 / 80 : ℝ) * log (number : ℝ))) :
    (∑ mark ∈ marks,
      (ordinaryVirtualMarkedProjectedCenter number mark (pilotLowEligible number) (pilotLowActive number)
        (pilotLowCoefficient number mark)).re) / 2 ≤
      (if ordinaryPilotRootCap (exp ((3 / 32 : ℝ) * log (number : ℝ))) = 73
        then (541936178375 : ℝ) / 1000000000000 else (536243594535 : ℝ) / 1000000000000) *
        pilotFullOrdinaryScale number := by
  let cap := ordinaryPilotRootCap (exp ((3 / 32 : ℝ) * log (number : ℝ)))
  have subset : (rootPrimes cap).toFinset ⊆ ordinaryPilotTail number := by rfl
  have someCoord : 11 ∈ ordinaryPilotTail number := by
    change 11 ∈ (rootPrimes cap).toFinset
    have regime : cap = 73 ∨ cap = 79 := by unfold cap ordinaryPilotRootCap; split <;> simp
    rcases regime with same | same
    · rw [same, pilotRootPrimes73]; decide +kernel
    · rw [same, pilotRootPrimes79]; decide +kernel
  rw [pilotLowPrincipal_center_sum_eq positive left right marks (fun p member => (support p member).1)]
  apply mul_le_mul_of_nonneg_right
  · exact pilotActualLowPrincipal_upper positive left right marks support _ ⟨11, someCoord⟩ subset
  · unfold pilotFullOrdinaryScale
    positivity

theorem pilotLowRosserPrincipal_ge_tailVolume (number mark : ℕ) :
    (∏ p ∈ ordinaryPilotTail number, (1 - rootPrimeDensity p)) ≤ pilotLowRosserPrincipal number mark := by
  let length := log (number : ℝ)
  let tail := ordinaryPilotTail number
  let density := ordinaryVirtualHit (∅ : Finset ℕ) 0
  let level := ordinaryMarkedLevel length mark
  let upper := fun sample : ↥tail → ℝ => (rosserMass rootPrimeDensity
    (actualLabelPass (ordinaryPhysicalLabel length (sieveSample tail sample)) level)
    (tail.sort (· ≥ ·)) []).1
  let μ := uniformLabelDraws tail
  let _ : IsProbabilityMeasure μ := uniformLabelDraws_probability tail
  have integrable : Integrable upper μ :=
    (integrable_rosserMass μ rootPrimeDensity
      (fun sample => actualLabelPass (ordinaryPhysicalLabel length (sieveSample tail sample)) level)
      (measurable_sampledRosserPass tail length level) (tail.sort (· ≥ ·)) []).1
  have agrees (p : ℕ) (member : p ∈ tail) : density p = rootPrimeDensity p := by
    have large := (show 2 < 7 by decide).trans (ordinaryPilotTail_prime member).1
    simp [density, ordinaryVirtualHit, large, ordinaryPrimeDensity, rootPrimeDensity]
  have realProduct :
      sieveProduct density (tail.sort (· ≥ ·)) = ∏ p ∈ tail, (1 - rootPrimeDensity p) := by
    have listProduct (primes : List ℕ) :
        sieveProduct density primes = (primes.map fun p => 1 - density p).prod := by
      induction primes with
      | nil => rfl
      | cons p rest ih => simp [sieveProduct, ih]
    rw [listProduct, ← List.prod_toFinset _ (Finset.sort_nodup _ _)]
    have same : (tail.sort (· ≥ ·)).toFinset = tail := by
      ext p
      simp
    rw [same]
    exact Finset.prod_congr rfl fun p member => congrArg (1 - ·) (agrees p member)
  have pointwise (sample : ↥tail → ℝ) : (∏ p ∈ tail, (1 - rootPrimeDensity p)) ≤ upper sample := by
    let passes := actualLabelPass (ordinaryPhysicalLabel length (sieveSample tail sample)) level
    have bounds := (rosserSandwich density (ordinaryVirtualHit_nonneg ∅ 0) (ordinaryVirtualHit_le_one ∅ 0)
      passes (tail.sort (· ≥ ·)) []).2
    rw [realProduct, ordinaryRosserMass_congr_density density rootPrimeDensity passes _ _
      (fun p member => agrees p ((Finset.mem_sort _).mp member))] at bounds
    exact bounds
  change (∏ p ∈ tail, (1 - rootPrimeDensity p)) ≤ ∫ sample, upper sample ∂μ
  have result := integral_mono (integrable_const (∏ p ∈ tail, (1 - rootPrimeDensity p))) integrable pointwise
  have univ : μ.real Set.univ = 1 := by simp
  simpa only [integral_const, univ, one_smul] using result

theorem pilotLowProjectedCenter_ge_refund {number mark : ℕ} (positive : 0 < number)
    (left : (4643 / 100 : ℝ) ≤ log (number : ℝ)) (right : log (number : ℝ) ≤ (4667 / 100 : ℝ))
    (prime : mark.Prime) :
    pilotFullOrdinaryScale number * (1 / ((mark : ℝ) - 1)) ≤
      (ordinaryVirtualMarkedProjectedCenter number mark (pilotLowEligible number) (pilotLowActive number)
        (pilotLowCoefficient number mark)).re := by
  rw [pilotLowProjectedCenter_re positive left right prime]
  unfold pilotFullOrdinaryScale
  dsimp only
  rw [← ordinaryPilotTailVolume_eq number]
  have primeLarge : (1 : ℝ) < mark := by exact_mod_cast prime.one_lt
  have nonnegative : 0 ≤ ((number : ℝ) / 6) * (5 / 16 : ℝ) * (1 / ((mark : ℝ) - 1)) := by positivity
  calc
    _ = ((number : ℝ) / 6) * (5 / 16 : ℝ) * (1 / ((mark : ℝ) - 1)) *
        ∏ p ∈ ordinaryPilotTail number, (1 - rootPrimeDensity p) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pilotLowRosserPrincipal_ge_tailVolume number mark) nonnegative

#print axioms pilotLowCoefficient_at_empty
#print axioms pilotLowCenter_sum_upper
#print axioms pilotLowProjectedCenter_ge_refund

end
end UnifiedSievePilot
