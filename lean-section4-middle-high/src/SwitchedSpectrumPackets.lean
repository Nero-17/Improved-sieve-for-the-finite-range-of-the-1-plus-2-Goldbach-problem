import SwitchedPacketBandMembership
import SwitchedSpectralHeadBands
import SwitchedConvolutionArray
import SwitchedSpectralConvolution

namespace UnifiedSievePilot

open Finset
open scoped Classical

noncomputable section

/-- A packet contains the original head, the two Selberg divisors and the
selected overlap. The order of the two divisors is retained. -/
abbrev SwitchedSpectrumPacket := Finset ℕ × Finset ℕ × Finset ℕ × Finset ℕ

def switchedSpectrumPackets (N radius : ℕ) : Finset SwitchedSpectrumPacket :=
  let primes := switchedEligiblePrimes radius
  let indices := switchedDivisorIndices primes radius
  ((switchedActiveHead N).powerset ×ˢ (indices ×ˢ (indices ×ˢ primes.powerset))).filter fun packet =>
    packet.2.2.2 ⊆ packet.2.1 ∩ packet.2.2.1 ∧
      ¬(packet.2.2.1 = packet.2.1 ∧ packet.1 = ∅ ∧ packet.2.2.2 = ∅)

theorem mem_switchedSpectrumPackets {N radius : ℕ} {head first second selected : Finset ℕ} :
    (head, first, second, selected) ∈ switchedSpectrumPackets N radius ↔
      head ⊆ switchedActiveHead N ∧
      first ∈ switchedDivisorIndices (switchedEligiblePrimes radius) radius ∧
      second ∈ switchedDivisorIndices (switchedEligiblePrimes radius) radius ∧
      selected ⊆ first ∩ second ∧ ¬(second = first ∧ head = ∅ ∧ selected = ∅) := by
  simp only [switchedSpectrumPackets, mem_filter, mem_product, mem_powerset]
  constructor
  · rintro ⟨⟨head, first, second, _⟩, chosen, nonprincipal⟩
    exact ⟨head, first, second, chosen, nonprincipal⟩
  · rintro ⟨head, first, second, chosen, nonprincipal⟩
    have selectedPrime := (chosen.trans inter_subset_left).trans (mem_powerset.mp (mem_filter.mp first).1)
    exact ⟨⟨head, first, second, selectedPrime⟩, chosen, nonprincipal⟩

def switchedSpectrumCoordinates (packet : SwitchedSpectrumPacket) : SwitchedConvolutionIndex :=
  let (_, first, second, selected) := packet
  ((∏ p ∈ (first ∩ second) \ selected, p),
    (∏ p ∈ selected, p), (∏ p ∈ first \ second, p), (∏ p ∈ second \ first, p))

def switchedSpectrumHeadModulus (packet : SwitchedSpectrumPacket) : ℕ := ∏ p ∈ packet.1, p

def switchedSpectrumBucket (packet : SwitchedSpectrumPacket) : ℕ :=
  switchedDyadicBand (switchedSpectrumHeadModulus packet) +
    switchedConvolutionKey (switchedConvolutionMap switchedDyadicBand (switchedSpectrumCoordinates packet))

def switchedSpectrumActive (packet : SwitchedSpectrumPacket) : Finset ℕ :=
  let (head, first, second, selected) := packet
  head ∪ (selected ∪ ((first \ second) ∪ (second \ first)))

def switchedSpectrumLocalSpacing (p : ℕ) : ℝ :=
  (2 * (p : ℝ) - 3) / ((p : ℝ) * ((p : ℝ) - 2))

def switchedSpectrumPacketMass (packet : SwitchedSpectrumPacket) : ℝ :=
  let (_, first, second, selected) := packet
  switchedDivisorWeight ((first ∩ second) \ selected) *
    ∏ p ∈ selected, ((p : ℝ) - 3) / ((p : ℝ) - 2)

def switchedSpectrumPacketSpacedMass (packet : SwitchedSpectrumPacket) : ℝ :=
  switchedSpectrumPacketMass packet * ∏ p ∈ switchedSpectrumActive packet, switchedSpectrumLocalSpacing p

private theorem primeProduct_inj {s t : Finset ℕ} (sp : ∀ p ∈ s, Nat.Prime p) (tp : ∀ p ∈ t, Nat.Prime p)
    (same : (∏ p ∈ s, p) = ∏ p ∈ t, p) : s = t := by
  rw [← Nat.primeFactors_prod sp, ← Nat.primeFactors_prod tp, same]

theorem switchedSpectrum_tailEligible {radius : ℕ} {first second : Finset ℕ}
    (left : first ∈ switchedDivisorIndices (switchedEligiblePrimes radius) radius)
    (right : second ∈ switchedDivisorIndices (switchedEligiblePrimes radius) radius) :
    first ∪ second ⊆ switchedEligiblePrimes radius := by
  intro p member
  exact (mem_union.mp member).elim ((mem_powerset.mp (mem_filter.mp left).1) ·)
    ((mem_powerset.mp (mem_filter.mp right).1) ·)

/-- Neither orientation of a Selberg pair is lost by taking the true
prime products of its four disjoint coordinates. -/
theorem switchedSpectrumCoordinates_inj {N radius : ℕ} {a b : SwitchedSpectrumPacket}
    (am : a ∈ switchedSpectrumPackets N radius) (bm : b ∈ switchedSpectrumPackets N radius)
    (heads : switchedSpectrumHeadModulus a = switchedSpectrumHeadModulus b)
    (coordinates : switchedSpectrumCoordinates a = switchedSpectrumCoordinates b) : a = b := by
  obtain ⟨ah, af, as, ac⟩ := a
  obtain ⟨bh, bf, bs, bc⟩ := b
  obtain ⟨ha, fa, sa, ca, _⟩ := mem_switchedSpectrumPackets.mp am
  obtain ⟨hb, fb, sb, cb, _⟩ := mem_switchedSpectrumPackets.mp bm
  have hp := switchedHeadModulus_injOn N (mem_powerset.mpr ha) (mem_powerset.mpr hb) heads
  have ap (p) (m : p ∈ af ∪ as) := (switchedEligiblePrimes_spec (switchedSpectrum_tailEligible fa sa m)).2.2
  have bp (p) (m : p ∈ bf ∪ bs) := (switchedEligiblePrimes_spec (switchedSpectrum_tailEligible fb sb m)).2.2
  have samePrincipal : (af ∩ as) \ ac = (bf ∩ bs) \ bc := primeProduct_inj
    (fun p m => ap p (mem_union_left _ (mem_inter.mp (mem_sdiff.mp m).1).1))
    (fun p m => bp p (mem_union_left _ (mem_inter.mp (mem_sdiff.mp m).1).1)) (congrArg Prod.fst coordinates)
  have sameSelected : ac = bc := primeProduct_inj
    (fun p m => ap p (mem_union_left _ (mem_inter.mp (ca m)).1))
    (fun p m => bp p (mem_union_left _ (mem_inter.mp (cb m)).1)) (congrArg (fun t => t.2.1) coordinates)
  have sameFirst : af \ as = bf \ bs := primeProduct_inj
    (fun p m => ap p (mem_union_left _ (mem_sdiff.mp m).1))
    (fun p m => bp p (mem_union_left _ (mem_sdiff.mp m).1)) (congrArg (fun t => t.2.2.1) coordinates)
  have sameSecond : as \ af = bs \ bf := primeProduct_inj
    (fun p m => ap p (mem_union_right _ (mem_sdiff.mp m).1))
    (fun p m => bp p (mem_union_right _ (mem_sdiff.mp m).1)) (congrArg (fun t => t.2.2.2) coordinates)
  have sameCommon : af ∩ as = bf ∩ bs := by
    rw [← sdiff_union_of_subset ca, samePrincipal, sameSelected, sdiff_union_of_subset cb]
  have firstSplit (f s : Finset ℕ) : (f ∩ s) ∪ (f \ s) = f := by
    ext p
    by_cases left : p ∈ f <;> by_cases right : p ∈ s <;> simp [left, right]
  have secondSplit (f s : Finset ℕ) : (f ∩ s) ∪ (s \ f) = s := by
    ext p
    by_cases left : p ∈ f <;> by_cases right : p ∈ s <;> simp [left, right]
  have afEq : af = bf := by
    rw [← firstSplit af as, ← firstSplit bf bs, sameCommon, sameFirst]
  have asEq : as = bs := by
    rw [← secondSplit af as, ← secondSplit bf bs, sameCommon, sameSecond]
  exact Prod.ext hp (Prod.ext afEq (Prod.ext asEq sameSelected))

theorem switchedSpectrumCoordinates_legal {N radius : ℕ} (radiusBound : radius ≤ 730)
    {packet : SwitchedSpectrumPacket} (member : packet ∈ switchedSpectrumPackets N radius) :
    switchedSpectrumCoordinates packet ∈ switchedConvolutionProduct switchedLegalCoordinates ∧
      switchedConvolutionSupported radius (switchedSpectrumCoordinates packet) := by
  obtain ⟨head, first, second, selected⟩ := packet
  obtain ⟨headOk, firstOk, secondOk, selectedOk, _⟩ := mem_switchedSpectrumPackets.mp member
  obtain ⟨tuple, _, radial, common, left, right⟩ :=
    switchedPacket_has_certified_bands radiusBound firstOk secondOk selectedOk headOk
  have products := switchedPacket_products firstOk secondOk selectedOk headOk
  exact ⟨by simpa only [switchedConvolutionProduct, switchedSpectrumCoordinates, mem_product] using
    And.intro (mem_filter.mp radial).1 (And.intro (mem_filter.mp common).1
      (And.intro (mem_filter.mp left).1 (mem_filter.mp right).1)), products.1, products.2.1⟩

private theorem keyZero_only_unit {n : ℕ} (zero : switchedDyadicBand n = 0) : n = 1 := by
  by_contra other
  simp [switchedDyadicBand, other] at zero

theorem switchedSpectrumBucket_ne_zero {N radius : ℕ} {packet : SwitchedSpectrumPacket}
    (member : packet ∈ switchedSpectrumPackets N radius) : switchedSpectrumBucket packet ≠ 0 := by
  obtain ⟨head, first, second, selected⟩ := packet
  obtain ⟨headOk, firstOk, secondOk, selection, nonprincipal⟩ := mem_switchedSpectrumPackets.mp member
  intro zero
  simp only [switchedSpectrumBucket, switchedSpectrumHeadModulus, switchedConvolutionKey, switchedConvolutionMap,
    switchedSpectrumCoordinates, Nat.add_eq_zero_iff] at zero
  have headEmpty : head = ∅ := switchedHeadModulus_injOn N (mem_powerset.mpr headOk) (by simp)
    (by simpa using keyZero_only_unit zero.1)
  have prime (p) (member : p ∈ first ∪ second) :=
    (switchedEligiblePrimes_spec (switchedSpectrum_tailEligible firstOk secondOk member)).2.2
  have selectedEmpty : selected = ∅ := primeProduct_inj
    (fun p member => prime p (mem_union_left _ (mem_inter.mp (selection member)).1)) (by simp)
    (by simpa using keyZero_only_unit zero.2.1.1)
  have leftEmpty : first \ second = ∅ := primeProduct_inj
    (fun p member => prime p (mem_union_left _ (mem_sdiff.mp member).1)) (by simp)
    (by simpa using keyZero_only_unit zero.2.1.2)
  have rightEmpty : second \ first = ∅ := primeProduct_inj
    (fun p member => prime p (mem_union_right _ (mem_sdiff.mp member).1)) (by simp)
    (by simpa using keyZero_only_unit zero.2.2)
  exact nonprincipal ⟨Subset.antisymm (sdiff_eq_empty_iff_subset.mp rightEmpty)
    (sdiff_eq_empty_iff_subset.mp leftEmpty), headEmpty, selectedEmpty⟩

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem tupleKeys_checked : switchedBandTuples.all (fun tuple => decide (tuple.key < 178)) = true := by
  decide +kernel

private theorem tupleMass_pos {tuple : SwitchedBandTuple} (member : tuple ∈ switchedBandTuples) : 0 < tuple.mass := by
  have positive : ∀ band ∈ switchedFiniteBands, 0 < band.radial ∧ 0 < band.selected ∧ 0 < band.count := by
    decide +kernel
  obtain ⟨r, j, u, v, _⟩ := mem_switchedBandTuples.mp member
  exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (positive _ r).1 (positive _ j).2.1)
    (positive _ u).2.2) (positive _ v).2.2

private theorem value_le_mapped_sum {α : Type*} {item : α} {items : List α} (member : item ∈ items)
    (value : α → ℕ) : value item ≤ (items.map value).sum := by
  induction items with
  | nil => simp at member
  | cons first rest ih =>
    rcases List.mem_cons.mp member with rfl | later
    · exact Nat.le_add_right _ _
    · exact (ih later).trans (Nat.le_add_left _ _)

/-- Every nonprincipal actual packet is covered by a row of the checked table. -/
theorem switchedSpectrumBucket_row {N radius : ℕ} (radiusBound : radius ≤ 730)
    {packet : SwitchedSpectrumPacket} (member : packet ∈ switchedSpectrumPackets N radius) :
    ∃ row ∈ switchedSpectralTable, row.bucket = switchedSpectrumBucket packet := by
  obtain ⟨head, first, second, selected⟩ := packet
  obtain ⟨headOk, firstOk, secondOk, selection, _⟩ := mem_switchedSpectrumPackets.mp member
  obtain ⟨entry, entryMem, entryMod, entryBand, _⟩ := switchedHeadBand_exists headOk
  obtain ⟨tuple, tupleMem, _, common, left, right⟩ :=
    switchedPacket_has_certified_bands radiusBound firstOk secondOk selection headOk
  have key : switchedSpectrumBucket (head, first, second, selected) = entry.band + tuple.key := by
    change switchedDyadicBand (∏ p ∈ head, p) +
      (switchedDyadicBand (∏ p ∈ selected, p) + switchedDyadicBand (∏ p ∈ first \ second, p) +
        switchedDyadicBand (∏ p ∈ second \ first, p)) = _
    rw [← entryMod, ← entryBand, (mem_filter.mp common).2, (mem_filter.mp left).2, (mem_filter.mp right).2]
    rfl
  have headBound : ∀ row ∈ switchedFiniteHeads, row.band ≤ 54 := by decide +kernel
  have tailBound := of_decide_eq_true (List.all_eq_true.mp tupleKeys_checked tuple tupleMem)
  have corePos : 0 < switchedCoreBandMass tuple.key := by
    have among : tuple ∈ switchedBandTuples.filter (fun candidate => candidate.key == tuple.key) := by
      simp [tupleMem]
    exact (tupleMass_pos tupleMem).trans_le (value_le_mapped_sum among SwitchedBandTuple.mass)
  have combinedPos : 0 < switchedFiniteConvolutionMass (entry.band + tuple.key) := by
    have prior := value_le_mapped_sum entryMem (fun row => if row.band ≤ entry.band + tuple.key then
      switchedCoreBandMass (entry.band + tuple.key - row.band) else 0)
    simp only [if_pos (Nat.le_add_right entry.band tuple.key), Nat.add_sub_cancel_left] at prior
    exact corePos.trans_le prior
  apply switchedFiniteConvolution_noMissingRow (switchedSpectrumBucket_ne_zero member)
  · rw [key]
    have headLe := headBound entry entryMem
    omega
  · rw [key]
    exact combinedPos.ne'

#print axioms switchedSpectrumCoordinates_inj
#print axioms switchedSpectrumBucket_row

end
end UnifiedSievePilot
