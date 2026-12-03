import SwitchedSpectrumPackets

namespace UnifiedSievePilot

open Finset

noncomputable section

/-- Remove the virtually missing primes from the principal intersection
of a physical packet. The exact removed divisor mass is retained. -/
theorem sprintTailSwitched_packetMass_splitMissing (N radius : ℕ) (packet : SwitchedSpectrumPacket) :
    let principal := (packet.2.1 ∩ packet.2.2.1) \ packet.2.2.2
    let missing := switchedMissingPrimes N radius
    switchedSpectrumPacketMass packet = switchedDivisorWeight (principal ∩ missing) *
      (switchedDivisorWeight (principal \ missing) *
        ∏ p ∈ packet.2.2.2, ((p : ℝ) - 3) / ((p : ℝ) - 2)) := by
  obtain ⟨head, first, second, selected⟩ := packet
  intro principal missing
  have partition : (principal ∩ missing) ∪ (principal \ missing) = principal := by
    ext p
    by_cases inPrincipal : p ∈ principal <;> by_cases inMissing : p ∈ missing <;> simp [inPrincipal, inMissing]
  have disjoint : Disjoint (principal ∩ missing) (principal \ missing) :=
    Finset.disjoint_left.mpr fun p common remaining => (mem_sdiff.mp remaining).2 (mem_inter.mp common).2
  have factorization : switchedDivisorWeight principal =
      switchedDivisorWeight (principal ∩ missing) * switchedDivisorWeight (principal \ missing) := by
    unfold switchedDivisorWeight
    conv_lhs => rw [← partition]
    rw [prod_union disjoint]
  change switchedDivisorWeight principal * _ = _
  rw [factorization, mul_assoc]

/-- Summing the removed squarefree divisor masses recovers exactly the
inverse of their joint survival probability. -/
theorem sprintTailSwitched_missingMass_powerset_eq (N radius : ℕ) :
    let missing := switchedMissingPrimes N radius
    (∑ subset ∈ missing.powerset, switchedDivisorWeight subset) =
      (switchedVirtualSurvivalProduct missing.toList)⁻¹ := by
  intro missing
  have fromList : (missing.toList.map switchedVirtualSurvival).prod =
      ∏ p ∈ missing, switchedVirtualSurvival p := by simp
  calc
    _ = ∏ p ∈ missing, (1 / ((p : ℝ) - 2) + 1) := by
      rw [Finset.prod_add]
      simp [switchedDivisorWeight]
    _ = ∏ p ∈ missing, (switchedVirtualSurvival p)⁻¹ := by
      apply prod_congr rfl
      intro p member
      have eligible := (mem_filter.mp member).1
      have large : (2 : ℝ) < p := by exact_mod_cast (show 2 < p from
        (by decide : 2 < 11).trans_le (switchedEligiblePrimes_spec eligible).1)
      have minusOne : 0 < (p : ℝ) - 1 := by linarith only [large]
      have minusTwo : 0 < (p : ℝ) - 2 := by linarith only [large]
      have survival : switchedVirtualSurvival p = ((p : ℝ) - 2) / ((p : ℝ) - 1) := by
        unfold switchedVirtualSurvival
        field_simp [minusOne.ne'] <;> ring
      rw [survival, inv_div]
      field_simp [minusTwo.ne'] <;> ring
    _ = _ := by rw [prod_inv_distrib, switchedVirtualSurvivalProduct, fromList]

#print axioms sprintTailSwitched_packetMass_splitMissing
#print axioms sprintTailSwitched_missingMass_powerset_eq

end

end UnifiedSievePilot
