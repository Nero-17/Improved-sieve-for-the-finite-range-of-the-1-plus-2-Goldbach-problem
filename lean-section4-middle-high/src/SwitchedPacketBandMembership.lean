import SwitchedFiniteConvolution
import SwitchedPacketCoordinates
import SwitchedSpectralEnvelope

namespace UnifiedSievePilot

open Finset
open scoped Classical

private theorem switchedCoordinate_legal (support : Finset ℕ) (eligibility : ∀ p ∈ support, 11 ≤ p ∧ p.Prime)
    (bound : (∏ p ∈ support, p) ≤ 730) :
    (∏ p ∈ support, p) ∈ switchedLegalCoordinates := by
  let value := ∏ p ∈ support, p
  have positive : 0 < value := prod_pos fun p member => (eligibility p member).2.pos
  have squarefree := ChenSections.SharedWindows.squarefree_prime_product support
    (fun p member => (eligibility p member).2)
  have factors : value.primeFactors = support := Nat.primeFactors_prod (fun p member => (eligibility p member).2)
  apply mem_filter.mpr
  refine ⟨mem_Icc.mpr ⟨positive, bound⟩, ?_⟩
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  refine ⟨?_, squarefree.nodup_primeFactorsList⟩
  intro p member
  have asFactor : p ∈ value.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactorsList member,
      Nat.dvd_of_mem_primeFactorsList member, positive.ne'⟩
  rw [factors] at asFactor
  exact (eligibility p asFactor).1

/-- Each actual Selberg packet is covered by the mathematical finite
convolution, using its genuine four squarefree products. -/
theorem switchedPacket_has_certified_bands {N radius : ℕ} {first second selected head : Finset ℕ}
    (radiusBound : radius ≤ 730)
    (firstAdmissible : first ∈ switchedDivisorIndices (switchedEligiblePrimes radius) radius)
    (secondAdmissible : second ∈ switchedDivisorIndices (switchedEligiblePrimes radius) radius)
    (selection : selected ⊆ first ∩ second) (headAdmissible : head ⊆ switchedActiveHead N) :
    let principal := ∏ p ∈ (first ∩ second) \ selected, p
    let chosen := ∏ p ∈ selected, p
    let exclusiveFirst := ∏ p ∈ first \ second, p
    let exclusiveSecond := ∏ p ∈ second \ first, p
    ∃ tuple ∈ switchedBandTuples,
      principal ∈ switchedCoordinateBand tuple.radial.key ∧
      chosen ∈ switchedCoordinateBand tuple.selected.key ∧
      exclusiveFirst ∈ switchedCoordinateBand tuple.left.key ∧
      exclusiveSecond ∈ switchedCoordinateBand tuple.right.key := by
  intro principal chosen exclusiveFirst exclusiveSecond
  have radiusCaps := switchedPacket_products firstAdmissible secondAdmissible selection headAdmissible
  have restrict : first ∪ second ⊆ switchedEligiblePrimes radius := fun p member =>
    (mem_union.mp member).elim ((mem_powerset.mp (mem_filter.mp firstAdmissible).1) ·)
      ((mem_powerset.mp (mem_filter.mp secondAdmissible).1) ·)
  have eligible (p : ℕ) (member : p ∈ first ∪ second) : 11 ≤ p ∧ p.Prime := by
    have spec := switchedEligiblePrimes_spec (restrict member)
    exact ⟨spec.1, spec.2.2⟩
  have principalSpec (p : ℕ) (member : p ∈ (first ∩ second) \ selected) : 11 ≤ p ∧ p.Prime :=
    eligible p (mem_union_left _ (mem_inter.mp (mem_sdiff.mp member).1).1)
  have chosenSpec (p : ℕ) (member : p ∈ selected) : 11 ≤ p ∧ p.Prime :=
    eligible p (mem_union_left _ (mem_inter.mp (selection member)).1)
  have firstSpec (p : ℕ) (member : p ∈ first \ second) : 11 ≤ p ∧ p.Prime :=
    eligible p (mem_union_left _ (mem_sdiff.mp member).1)
  have secondSpec (p : ℕ) (member : p ∈ second \ first) : 11 ≤ p ∧ p.Prime :=
    eligible p (mem_union_right _ (mem_sdiff.mp member).1)
  have principalPositive : 0 < principal := prod_pos fun p member => (principalSpec p member).2.pos
  have chosenPositive : 0 < chosen := prod_pos fun p member => (chosenSpec p member).2.pos
  have firstPositive : 0 < exclusiveFirst := prod_pos fun p member => (firstSpec p member).2.pos
  have secondPositive : 0 < exclusiveSecond := prod_pos fun p member => (secondSpec p member).2.pos
  have leftBound : principal * chosen * exclusiveFirst ≤ 730 := radiusCaps.1.trans radiusBound
  have rightBound : principal * chosen * exclusiveSecond ≤ 730 := radiusCaps.2.1.trans radiusBound
  have leftPositive := Nat.mul_pos (Nat.mul_pos principalPositive chosenPositive) firstPositive
  have rightPositive := Nat.mul_pos (Nat.mul_pos principalPositive chosenPositive) secondPositive
  have principalLegal : principal ∈ switchedLegalCoordinates :=
    switchedCoordinate_legal _ principalSpec
      ((Nat.le_of_dvd leftPositive ((dvd_mul_right principal chosen).trans (dvd_mul_right _ _))).trans leftBound)
  have chosenLegal : chosen ∈ switchedLegalCoordinates :=
    switchedCoordinate_legal _ chosenSpec
      ((Nat.le_of_dvd leftPositive ((dvd_mul_left chosen principal).trans (dvd_mul_right _ _))).trans leftBound)
  have firstLegal : exclusiveFirst ∈ switchedLegalCoordinates :=
    switchedCoordinate_legal _ firstSpec
      ((Nat.le_of_dvd leftPositive (dvd_mul_left _ _)).trans leftBound)
  have secondLegal : exclusiveSecond ∈ switchedLegalCoordinates :=
    switchedCoordinate_legal _ secondSpec
      ((Nat.le_of_dvd rightPositive (dvd_mul_left _ _)).trans rightBound)
  obtain ⟨radial, radialMem, radialKey⟩ := switchedFiniteBand_exists principalLegal
  obtain ⟨common, commonMem, commonKey⟩ := switchedFiniteBand_exists chosenLegal
  obtain ⟨left, leftMem, leftKey⟩ := switchedFiniteBand_exists firstLegal
  obtain ⟨right, rightMem, rightKey⟩ := switchedFiniteBand_exists secondLegal
  have radialIn : principal ∈ switchedCoordinateBand radial.key := mem_filter.mpr ⟨principalLegal, radialKey⟩
  have commonIn : chosen ∈ switchedCoordinateBand common.key := mem_filter.mpr ⟨chosenLegal, commonKey⟩
  have leftIn : exclusiveFirst ∈ switchedCoordinateBand left.key := mem_filter.mpr ⟨firstLegal, leftKey⟩
  have rightIn : exclusiveSecond ∈ switchedCoordinateBand right.key := mem_filter.mpr ⟨secondLegal, rightKey⟩
  have support := switchedBandSupport
    ((switchedFiniteBand_exact radial radialMem).1 principal radialIn)
    ((switchedFiniteBand_exact common commonMem).1 chosen commonIn)
    ((switchedFiniteBand_exact left leftMem).1 exclusiveFirst leftIn)
    ((switchedFiniteBand_exact right rightMem).1 exclusiveSecond rightIn)
    leftBound rightBound
  exact ⟨⟨radial, common, left, right⟩,
    mem_switchedBandTuples.mpr ⟨radialMem, commonMem, leftMem, rightMem, support⟩,
    radialIn, commonIn, leftIn, rightIn⟩

#print axioms switchedPacket_has_certified_bands

end UnifiedSievePilot
