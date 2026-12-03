import SwitchedHeadedPackets

namespace UnifiedSievePilot

open Finset ChenSections.PrimitiveCharacters
open scoped Classical BigOperators

noncomputable section

def switchedHeadedPacketValue (N radius short r s : ℕ) (head common selected exclusive : Finset ℕ) : ℂ :=
  let active := head ∪ (selected ∪ exclusive)
  if ∀ p ∈ selected ∪ exclusive, p ∉ switchedMissingPrimes N radius then
    Complex.ofReal
      (switchedDivisorWeight head * (∏ p ∈ selected, (3 - (p : ℝ))) *
        (∏ p ∈ common \ selected, ((p : ℝ) - 2)) *
        switchedShortUnitGate N radius short (common \ selected)) *
      (-1 : ℂ) ^ active.card *
      ∑ χ ∈ primitiveFamily (∏ p ∈ active, p), star (χ N) * χ (short * r * s)
  else 0

/-- The head and squarefree pair of the actual triple expand into the
single family of primitive conductors occurring in the positive envelope. -/
theorem switchedHeadTimesPair_eq_headedExpansion {N radius short r s : ℕ}
    (shortPrime : short.Prime) (shortAbove : 7 < short)
    (firstLong : r.Prime) (secondLong : s.Prime)
    (radiusLower : 7 ≤ radius) (rAbove : radius < r) (sAbove : radius < s)
    (ordered : short * r * s ≤ N)
    (first second : Finset ℕ) (eligible : first ∪ second ⊆ switchedEligiblePrimes radius) :
    let input := short * r * s
    let common := first ∩ second
    let exclusive := (first \ second) ∪ (second \ first)
    Complex.ofReal (switchedHeadIndicator N (N - input) * switchedPairProduct N input radius first second) =
      (ordinaryHeadVolume N : ℂ) *
        ∑ head ∈ (switchedActiveHead N).powerset, ∑ selected ∈ common.powerset,
          switchedHeadedPacketValue N radius short r s head common selected exclusive := by
  intro input common exclusive
  have unit (p : ℕ) (member : p ∈ switchedActiveHead N) : ¬p ∣ input := by
    obtain ⟨_, small, prime⟩ := (mem_ordinaryHeadPrimes_iff p).mp (mem_filter.mp member).1
    exact oddSmallHead_unit_triple prime small shortPrime firstLong secondLong shortAbove
      (radiusLower.trans_lt rAbove) (radiusLower.trans_lt sAbove)
  have belongs : common ∪ exclusive ⊆ switchedEligiblePrimes radius := by
    intro p member
    apply eligible
    rcases mem_union.mp member with both | oneSide
    · exact mem_union_left _ (mem_inter.mp both).1
    · rcases mem_union.mp oneSide with firstMember | secondMember
      · exact mem_union_left _ (mem_sdiff.mp firstMember).1
      · exact mem_union_right _ (mem_sdiff.mp secondMember).1
  have disjoint : Disjoint common exclusive := by
    rw [Finset.disjoint_left]
    intro p both oneSide
    obtain ⟨left, right⟩ := mem_inter.mp both
    rcases mem_union.mp oneSide with firstMember | secondMember
    · exact (mem_sdiff.mp firstMember).2 right
    · exact (mem_sdiff.mp secondMember).2 left
  rw [switchedHeadIndicator_eq_packets unit, switchedPairProduct_eq_packets N input radius first second eligible]
  rw [mul_assoc, Complex.ofReal_mul]
  congr 1
  rw [Finset.sum_mul, Complex.ofReal_sum]
  apply sum_congr rfl
  intro head headMember
  rw [Finset.mul_sum, Complex.ofReal_sum]
  apply sum_congr rfl
  intro selected member
  simp only [switchedHeadedPacketValue]
  by_cases noMissing : ∀ p ∈ selected ∪ exclusive, p ∉ switchedMissingPrimes N radius
  · rw [ite_eq_left noMissing]
    have packet := switchedHeadedPacket_eq_primitive (mem_powerset.mp headMember)
      (mem_powerset.mp member) disjoint belongs noMissing firstLong secondLong rAbove sAbove ordered
    convert packet using 2
    · ring
    · simp only [Nat.cast_mul]
  · rw [ite_eq_right noMissing]
    push Not at noMissing
    obtain ⟨p, member, missing⟩ := noMissing
    rcases mem_union.mp member with pSelected | pExclusive
    · have zero : (∏ p ∈ selected, switchedCommonActive N input radius p) = 0 :=
        prod_eq_zero pSelected (ite_eq_left missing)
      rw [zero, zero_mul, zero_mul, mul_zero, Complex.ofReal_zero]
    · have zero : (∏ p ∈ exclusive, switchedExclusiveActive N input radius p) = 0 :=
        prod_eq_zero pExclusive (ite_eq_left missing)
      rw [zero, mul_zero, mul_zero, Complex.ofReal_zero]

#print axioms switchedHeadTimesPair_eq_headedExpansion

end

end UnifiedSievePilot
