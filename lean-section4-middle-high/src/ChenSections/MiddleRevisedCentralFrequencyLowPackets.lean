import ChenSections.MiddleRevisedCentralFrequencyLowHead

namespace ChenSections.MiddleRevised

open Finset Real

noncomputable section

/-- A finite family of physical packets injects into the relaxed conductor
prefixes. The bound on each packet may already include its character sum. -/
theorem commonFrequency_lowConductorPacketSum_le {ι : Type*} {N D : ℕ} {L bound : ℝ}
    (packets : Finset ι) (r j v u : ι → ℕ) (cost : ι → ℝ) (boundNonnegative : 0 ≤ bound)
    (oneToOne : Set.InjOn (fun packet => (r packet, j packet, v packet, u packet)) (packets : Set ι))
    (covered : ∀ packet ∈ packets,
      r packet ∈ upperSwitchSelbergIndices N (upperSwitchSelbergLevel L) ∧
      j packet ∈ commonFrequencyCoprimePrefix (upperSwitchSelbergLevel L / (r packet : ℝ)) ∧
      v packet ∈ commonFrequencyCoprimePrefix (upperSwitchSelbergLevel L / (r packet : ℝ) / (j packet : ℝ)) ∧
      u packet ∈ commonFrequencyLowConductorU D (commonFrequencyCut L)
        (upperSwitchSelbergLevel L / (r packet : ℝ)) (j packet) (v packet))
    (pointwise : ∀ packet ∈ packets, cost packet ≤ upperSwitchSelbergWeight (r packet) * bound) :
    (∑ packet ∈ packets, cost packet) ≤ commonFrequencyLowConductorMass N L D * bound := by
  classical
  let level := upperSwitchSelbergLevel L
  let cut := commonFrequencyCut L
  let encode (packet : ι) : Σ _r : ℕ, Σ _j : ℕ, Σ _v : ℕ, ℕ :=
    ⟨r packet, j packet, v packet, u packet⟩
  let enlarged := (upperSwitchSelbergIndices N level).sigma fun r =>
    (commonFrequencyCoprimePrefix (level / (r : ℝ))).sigma fun j =>
      (commonFrequencyCoprimePrefix (level / (r : ℝ) / (j : ℝ))).sigma fun v =>
        commonFrequencyLowConductorU D cut (level / (r : ℝ)) j v
  have encodeInjective : Set.InjOn encode (packets : Set ι) := by
    intro first firstIn second secondIn equal
    exact oneToOne firstIn secondIn (congrArg (fun packet =>
      (packet.1, packet.2.1, packet.2.2.1, packet.2.2.2)) equal)
  have subset : packets.image encode ⊆ enlarged := by
    intro packet membership
    obtain ⟨original, originalMembership, rfl⟩ := mem_image.mp membership
    obtain ⟨rIn, jIn, vIn, uIn⟩ := covered original originalMembership
    exact mem_sigma.mpr ⟨rIn, mem_sigma.mpr ⟨jIn, mem_sigma.mpr ⟨vIn, uIn⟩⟩⟩
  have mass : (∑ packet ∈ enlarged, upperSwitchSelbergWeight packet.1) =
      commonFrequencyLowConductorMass N L D := by
    unfold enlarged commonFrequencyLowConductorMass commonFrequencyLowTripleCount
    simp only [sum_sigma, mul_sum]
    refine sum_congr rfl fun r _ => sum_congr rfl fun j _ => sum_congr rfl fun v _ => ?_
    rw [sum_const, nsmul_eq_mul]
    exact mul_comm _ _
  calc
    _ ≤ ∑ packet ∈ packets, upperSwitchSelbergWeight (r packet) * bound := sum_le_sum pointwise
    _ = ∑ packet ∈ packets.image encode, upperSwitchSelbergWeight packet.1 * bound := by
      rw [sum_image (fun first firstIn second secondIn equal => encodeInjective firstIn secondIn equal)]
    _ ≤ ∑ packet ∈ enlarged, upperSwitchSelbergWeight packet.1 * bound :=
      sum_le_sum_of_subset_of_nonneg subset fun packet _ _ =>
        mul_nonneg (upperSwitchSelbergWeight_nonneg packet.1) boundNonnegative
    _ = _ := by rw [← sum_mul, mass]

/-- The actual normalized head mixture may be summed after the finite packet
injection, with the common low-conductor factor from R009. -/
theorem commonFrequency_lowConductorHeadPacketSum_le {ι : Type*} {N : ℕ} {L bound : ℝ}
    (lengthLower : 90 ≤ L) (packets : Finset ℕ → Finset ι) (r j v u : ι → ℕ)
    (cost : Finset ℕ → ι → ℝ) (boundNonnegative : 0 ≤ bound)
    (oneToOne : ∀ selected ∈ upperSwitchSelbergHeadPrimes.powerset,
      Set.InjOn (fun packet => (r packet, j packet, v packet, u packet)) (packets selected : Set ι))
    (covered : ∀ selected ∈ upperSwitchSelbergHeadPrimes.powerset, ∀ packet ∈ packets selected,
      r packet ∈ upperSwitchSelbergIndices N (upperSwitchSelbergLevel L) ∧
      j packet ∈ commonFrequencyCoprimePrefix (upperSwitchSelbergLevel L / (r packet : ℝ)) ∧
      v packet ∈ commonFrequencyCoprimePrefix (upperSwitchSelbergLevel L / (r packet : ℝ) / (j packet : ℝ)) ∧
      u packet ∈ commonFrequencyLowConductorU (commonFrequencyHeadModulus selected) (commonFrequencyCut L)
        (upperSwitchSelbergLevel L / (r packet : ℝ)) (j packet) (v packet))
    (pointwise : ∀ selected ∈ upperSwitchSelbergHeadPrimes.powerset, ∀ packet ∈ packets selected,
      cost selected packet ≤ upperSwitchSelbergWeight (r packet) * bound) :
    (∑ selected ∈ upperSwitchSelbergHeadPrimes.powerset,
      commonFrequencyHeadWeight N selected * ∑ packet ∈ packets selected, cost selected packet) ≤
      bound * (0.229 * (0.138 * commonFrequencyHarmonicUpper (upperSwitchSelbergLevel L) *
        commonFrequencyCut L * sqrt (upperSwitchSelbergLevel L))) := by
  calc
    _ ≤ ∑ selected ∈ upperSwitchSelbergHeadPrimes.powerset,
        commonFrequencyHeadWeight N selected *
          (commonFrequencyLowConductorMass N L (commonFrequencyHeadModulus selected) * bound) := by
      apply sum_le_sum
      intro selected member
      exact mul_le_mul_of_nonneg_left
        (commonFrequency_lowConductorPacketSum_le (packets selected) r j v u (cost selected)
          boundNonnegative (oneToOne selected member) (covered selected member) (pointwise selected member))
        (commonFrequency_head_weight_nonneg N selected)
    _ = bound * (∑ selected ∈ upperSwitchSelbergHeadPrimes.powerset,
        commonFrequencyHeadWeight N selected * commonFrequencyLowConductorMass N L (commonFrequencyHeadModulus selected)) := by
      rw [mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (commonFrequency_lowConductorHeadMass_le N lengthLower) boundNonnegative

#print axioms commonFrequency_lowConductorPacketSum_le
#print axioms commonFrequency_lowConductorHeadPacketSum_le

end

end ChenSections.MiddleRevised
