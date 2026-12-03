import SprintTailSwitchedPacketStrip

namespace UnifiedSievePilot

open Finset
open scoped Classical

noncomputable section

def sprintTailSwitchedNoMissing (N radius : ℕ) (packet : SwitchedSpectrumPacket) : Prop :=
  ∀ p ∈ packet.2.2.2 ∪ ((packet.2.1 \ packet.2.2.1) ∪ (packet.2.2.1 \ packet.2.1)),
    p ∉ switchedMissingPrimes N radius

/-- After stripping the virtual common factor, any positive envelope on the
larger packet set bounds the actual sum with exactly one missing-factor product. -/
theorem sprintTailSwitched_positive_mass_transport (N radius : ℕ)
    (target : Finset SwitchedSpectrumPacket) (envelope : SwitchedSpectrumPacket → ℝ)
    (nonnegative : ∀ packet ∈ target, 0 ≤ envelope packet)
    (superset : ∀ packet ∈ switchedSpectrumPackets N radius, sprintTailSwitchedNoMissing N radius packet →
      sprintTailSwitched_stripMissing N radius packet ∈ target) :
    let missing := switchedMissingPrimes N radius
    let removed (packet : SwitchedSpectrumPacket) := ((packet.2.1 ∩ packet.2.2.1) \ packet.2.2.2) ∩ missing
    (∑ packet ∈ (switchedSpectrumPackets N radius).filter (sprintTailSwitchedNoMissing N radius),
      switchedDivisorWeight (removed packet) * envelope (sprintTailSwitched_stripMissing N radius packet)) ≤
      (switchedVirtualSurvivalProduct missing.toList)⁻¹ * ∑ packet ∈ target, envelope packet := by
  intro missing removed
  let domain := (switchedSpectrumPackets N radius).filter (sprintTailSwitchedNoMissing N radius)
  let transfer (packet : SwitchedSpectrumPacket) := (removed packet, sprintTailSwitched_stripMissing N radius packet)
  let restore (both : Finset ℕ × SwitchedSpectrumPacket) : SwitchedSpectrumPacket :=
    (both.2.1, both.2.2.1 ∪ both.1, both.2.2.2.1 ∪ both.1, both.2.2.2.2)
  let value (both : Finset ℕ × SwitchedSpectrumPacket) := switchedDivisorWeight both.1 * envelope both.2
  have restores (packet : SwitchedSpectrumPacket) (member : packet ∈ domain) : restore (transfer packet) = packet := by
    have geometry := sprintTailSwitched_stripMissing_spec (mem_filter.mp member).1 (mem_filter.mp member).2
    change (packet.1, (sprintTailSwitched_stripMissing N radius packet).2.1 ∪ removed packet,
      (sprintTailSwitched_stripMissing N radius packet).2.2.1 ∪ removed packet, packet.2.2.2) = packet
    rw [geometry.2.2.2.1, geometry.2.2.2.2.1]
  have injective : Set.InjOn transfer (↑domain : Set SwitchedSpectrumPacket) := by
    intro first firstIn second secondIn equality
    exact (restores first firstIn).symm.trans ((congrArg restore equality).trans (restores second secondIn))
  have included : domain.image transfer ⊆ missing.powerset ×ˢ target := by
    intro pair member
    obtain ⟨packet, inDomain, rfl⟩ := mem_image.mp member
    exact mem_product.mpr ⟨mem_powerset.mpr inter_subset_right,
      superset packet (mem_filter.mp inDomain).1 (mem_filter.mp inDomain).2⟩
  have positiveWeight (subset : Finset ℕ) (member : subset ∈ missing.powerset) :
      0 ≤ switchedDivisorWeight subset := by
    unfold switchedDivisorWeight
    apply prod_nonneg
    intro p memberOfSubset
    have eligible := (mem_filter.mp ((mem_powerset.mp member) memberOfSubset)).1
    have large : (2 : ℝ) < p := by exact_mod_cast (show 2 < p from
      (by decide : 2 < 11).trans_le (switchedEligiblePrimes_spec eligible).1)
    exact div_nonneg zero_le_one (sub_nonneg.mpr large.le)
  change (∑ packet ∈ domain, value (transfer packet)) ≤ _
  rw [← Finset.sum_image injective]
  calc
    _ ≤ ∑ pair ∈ missing.powerset ×ˢ target, value pair :=
      sum_le_sum_of_subset_of_nonneg included (fun pair member _ =>
        mul_nonneg (positiveWeight pair.1 (mem_product.mp member).1) (nonnegative pair.2 (mem_product.mp member).2))
    _ = _ := by
      rw [Finset.sum_product]
      simp only [value, ← Finset.mul_sum, ← Finset.sum_mul]
      rw [sprintTailSwitched_missingMass_powerset_eq N radius]

#print axioms sprintTailSwitched_positive_mass_transport

end

end UnifiedSievePilot
