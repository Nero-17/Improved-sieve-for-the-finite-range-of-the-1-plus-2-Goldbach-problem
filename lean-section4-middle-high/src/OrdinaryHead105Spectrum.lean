import OrdinaryCRTAlgebra
import OrdinaryAveragedSpectrum

namespace UnifiedSievePilot

open Finset
open ChenSections.LowerSwitchedProofCharacters (modulus)
open scoped Classical

noncomputable section

def ordinarySpectrumHead : Finset ℕ := {3, 5, 7}

def ordinarySpectrumAllowed (family : Finset (Finset ℕ)) (divisor : Finset ℕ) : Prop :=
  (divisor.filter (fun p => 7 < p)) ∈ family

private theorem ordinarySpectrumHead_support : ∀ p ∈ ordinarySpectrumHead, p.Prime ∧ 3 ≤ p ∧ p ≤ 7 := by
  intro p member
  simp [ordinarySpectrumHead] at member
  rcases member with rfl | rfl | rfl <;> decide

private theorem ordinarySpectrumHead_volume : (∏ p ∈ ordinarySpectrumHead, (1 - ordinaryPrimeDensity p)) = (5 / 16 : ℝ) := by
  norm_num [ordinarySpectrumHead, ordinaryPrimeDensity, Finset.prod_insert]

private theorem ordinarySpectrumHead_card : ordinarySpectrumHead.card = 3 := by decide +kernel

private theorem ordinarySpectrumHead_log :
    (∑ conductor ∈ ordinarySpectrumHead.powerset, Real.log (modulus conductor : ℝ)) = 4 * Real.log 105 := by
  have eight : ordinarySpectrumHead.powerset = ({∅, {3}, {5}, {7}, {3, 5}, {3, 7}, {5, 7}, {3, 5, 7}} : Finset (Finset ℕ)) := by
    decide +kernel
  rw [eight]
  simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]
  norm_num [modulus, Finset.prod_insert]
  rw [show (15 : ℝ) = 3 * 5 by norm_num, Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) (by norm_num : (5 : ℝ) ≠ 0),
    show (21 : ℝ) = 3 * 7 by norm_num, Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) (by norm_num : (7 : ℝ) ≠ 0),
    show (35 : ℝ) = 5 * 7 by norm_num, Real.log_mul (by norm_num : (5 : ℝ) ≠ 0) (by norm_num : (7 : ℝ) ≠ 0),
    show (105 : ℝ) = 3 * 5 * 7 by norm_num,
    Real.log_mul (by norm_num : (3 * 5 : ℝ) ≠ 0) (by norm_num : (7 : ℝ) ≠ 0),
    Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) (by norm_num : (5 : ℝ) ≠ 0)]
  ring

/-- The actual primitive-character mass and logarithmic moment at the exact
head 105, with the ordinary Rosser tail given by its allowed family. -/
theorem ordinaryHead105Spectrum_bounds (tail : Finset ℕ) (family : Finset (Finset ℕ))
    (tailEligible : ∀ p ∈ tail, p.Prime ∧ 7 < p)
    (supported : ∀ d ∈ family, d ⊆ tail) (degree : ∀ d ∈ family, d.card ≤ 8)
    (downward : ∀ d ∈ family, ∀ smaller ⊆ d, smaller ∈ family)
    (density : (∑ p ∈ tail, ordinaryPrimeDensity p) ≤ 1) :
    let coeff := ordinaryCRTSignCoefficient (ordinarySpectrumAllowed family)
    let full := ordinarySpectrumHead ∪ tail
    ordinaryCRTFourierMoment full coeff (fun _ => 1) ≤
      (5 / 2 : ℝ) * (∑ d ∈ family, ordinaryPositiveMass d) ∧
    ordinaryCRTFourierMoment full coeff (fun m => Real.log (m : ℝ)) ≤
      (5 / 2 : ℝ) * ((∑ d ∈ family, ordinaryPositiveLogMoment d) +
        Real.log 105 / 2 * ∑ d ∈ family, ordinaryPositiveMass d) := by
  dsimp only
  have separate : Disjoint ordinarySpectrumHead tail := Finset.disjoint_left.mpr (fun p inHead inTail =>
    (not_lt_of_ge (ordinarySpectrumHead_support p inHead).2.2) (tailEligible p inTail).2)
  have admissible (p : ℕ) (member : p ∈ ordinarySpectrumHead ∪ tail) : p.Prime ∧ 3 ≤ p := by
    rcases Finset.mem_union.mp member with inHead | inTail
    · exact ⟨(ordinarySpectrumHead_support p inHead).1, (ordinarySpectrumHead_support p inHead).2.1⟩
    · exact ⟨(tailEligible p inTail).1, (by decide : 3 ≤ 7).trans (tailEligible p inTail).2.le⟩
  have exactHead : ∀ h ⊆ ordinarySpectrumHead, ∀ t ⊆ tail,
      ordinarySpectrumAllowed family (h ∪ t) ↔ t ∈ family := by
    intro h headSubset t tailSubset
    unfold ordinarySpectrumAllowed
    have selected : (h ∪ t).filter (fun p => 7 < p) = t := by
      ext p
      constructor
      · intro present
        obtain ⟨included, large⟩ := Finset.mem_filter.mp present
        rcases Finset.mem_union.mp included with inHead | inTail
        · exact ((not_lt_of_ge (ordinarySpectrumHead_support p (headSubset inHead)).2.2) large).elim
        · exact inTail
      · intro present
        exact Finset.mem_filter.mpr ⟨Finset.mem_union_right _ present, (tailEligible p (tailSubset present)).2⟩
    rw [selected]
  have budget : (1 + (1 : ℝ)) * (∑ p ∈ tail, ordinaryPrimeDensity p) ≤ 2 := by
    linarith only [density]
  have absolute := ordinaryCRTExactHead_absoluteMoment_le ordinarySpectrumHead tail separate admissible family
    supported degree downward (ordinarySpectrumAllowed family) exactHead zero_le_one le_rfl budget
  have logarithmic := ordinaryCRTExactHead_logMoment_le ordinarySpectrumHead tail separate admissible family
    supported degree downward (ordinarySpectrumAllowed family) exactHead zero_le_one le_rfl budget
  have localMass (p : ℕ) : 1 - ordinaryPrimeDensity p - 1 * ordinaryPrimeDensity p = 1 - 2 * ordinaryPrimeDensity p := by ring
  constructor
  · rw [ordinarySpectrumHead_volume, ordinarySpectrumHead_card] at absolute
    simp_rw [localMass] at absolute
    norm_num at absolute
    exact absolute
  · rw [ordinarySpectrumHead_volume, ordinarySpectrumHead_card, ordinarySpectrumHead_log] at logarithmic
    simp_rw [localMass] at logarithmic
    refine logarithmic.trans_eq ?_
    unfold ordinaryPositiveMass ordinaryPositiveLogMoment
    ring

theorem ordinaryPilotHead105Spectrum_bounds {number : ℕ} (numberPositive : 0 < number)
    (left : (4643 / 100 : ℝ) ≤ Real.log (number : ℝ))
    (right : Real.log (number : ℝ) ≤ (4667 / 100 : ℝ))
    (sample : ℕ → ℝ) (sampleUnit : ∀ p, 0 ≤ sample p ∧ sample p ≤ 1)
    (parity : OrdinaryParity) {level : ℝ} (levelBound : level ≤ 19 / 40) :
    let length := Real.log (number : ℝ)
    let primes := (rootPrimes (ordinaryPilotRootCap (Real.exp ((3 / 32 : ℝ) * length)))).toFinset
    let family := ordinaryAcceptedFamily primes parity (fun p => ordinaryPhysicalLabel length sample p / length) level
    let coeff := ordinaryCRTSignCoefficient (ordinarySpectrumAllowed family)
    let full := ordinarySpectrumHead ∪ primes
    ordinaryCRTFourierMoment full coeff (fun _ => 1) ≤
      (5 / 2 : ℝ) * (∑ d ∈ family, ordinaryPositiveMass d) ∧
    ordinaryCRTFourierMoment full coeff (fun m => Real.log (m : ℝ)) ≤
      (5 / 2 : ℝ) * ((∑ d ∈ family, ordinaryPositiveLogMoment d) +
        Real.log 105 / 2 * ∑ d ∈ family, ordinaryPositiveMass d) := by
  dsimp only
  let length := Real.log (number : ℝ)
  let cutoff := Real.exp ((3 / 32 : ℝ) * length)
  let primes := (rootPrimes (ordinaryPilotRootCap cutoff)).toFinset
  let label := fun p => ordinaryPhysicalLabel length sample p / length
  have bounds := ordinaryPilot_primeCutoff left right
  have notPrime : cutoff ≠ 79 := ordinaryPrimeCutoff_ne_prime numberPositive (by decide : Nat.Prime 79)
  have physicalPrimes : primes = ordinaryPrimePrefix ⌊cutoff⌋₊ := by
    unfold primes
    rw [rootPrimes_toFinset_eq_ordinaryPrimePrefix, ordinaryPilot_realPrefix bounds.1 bounds.2]
    unfold ordinaryPilotRootCap
    by_cases below : cutoff < 79
    · rw [ite_eq_left below, ite_eq_left below.le]
    · rw [ite_eq_right below, ite_eq_right (fun atMost => notPrime (le_antisymm atMost (le_of_not_gt below)))]
  have eligible (p : ℕ) (member : p ∈ primes) : p.Prime ∧ 7 < p := by
    rw [physicalPrimes] at member
    exact ⟨(Finset.mem_filter.mp member).2.2, (Finset.mem_filter.mp member).2.1⟩
  have density : (∑ p ∈ primes, ordinaryPrimeDensity p) ≤ 1 := by
    rw [physicalPrimes]
    exact (ordinaryPilot_realPrefix_primeDensity bounds.1 bounds.2).le
  have uniform := ordinaryPilot_actualLabelLaws left right sample sampleUnit
  exact ordinaryHead105Spectrum_bounds primes _ eligible (ordinaryAcceptedFamily_supported primes parity label level)
    (ordinaryAcceptedFamily_pilotDegree primes parity label level levelBound uniform.1)
    (ordinaryAcceptedFamily_downward primes parity label level uniform.2) density

#print axioms ordinaryHead105Spectrum_bounds
#print axioms ordinaryPilotHead105Spectrum_bounds

end

end UnifiedSievePilot
