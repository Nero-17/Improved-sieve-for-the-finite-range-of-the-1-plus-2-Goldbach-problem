import ChenSections.MiddleRevisedCentralFrequencyHighAmplitude
import ChenSections.MiddleRevisedCentralFrequencyGroup

namespace ChenSections.MiddleRevised

open Finset Real Section4Windows SquarefreeCharacters PrimitiveCharacters LowerSwitchedProofMellin
open scoped Classical

noncomputable section

/-- Evaluate the three high-conductor Mellin columns on a common prime character sequence. -/
def commonFrequencyHighColumnProduct {N : ℕ} (lengthLower : 90 ≤ log (N : ℝ))
    (r : ℕ) (height : ℝ) (character : ℕ → ℂ) : ℂ :=
  let column (points : Finset ℕ) (weight : ℝ → ℝ) :=
    ∑ p ∈ points, (weight (log (p : ℝ)) : ℂ) * (p : ℂ) ^ (-critical height) * character p
  column (commonFrequencyShortPrimes N r) (commonFrequencyShortWindow lengthLower).ramp *
    column (commonFrequencyLongDifferencePrimes N)
      (fun x => (commonFrequencyLongWindow lengthLower).ramp x - (commonFrequencyUpperWindow lengthLower).ramp x) *
    column ((range N).filter Nat.Prime)
      (fun x => (commonFrequencyLongWindow lengthLower).ramp x + (commonFrequencyUpperWindow lengthLower).ramp x)

/-- The exact signed spectral block is bounded by the full fixed-modulus average over `Djv` and primitive `u`. -/
theorem commonFrequency_high_spectral_block_le {N : ℕ} (lengthLower : 90 ≤ log (N : ℝ))
    {selected : Finset ℕ} {pair : UpperSwitchSelbergPair}
    (selectedMem : selected ∈ upperSwitchSelbergHeadPrimes.powerset)
    (admissible : pair.IsAdmissible N (upperSwitchSelbergLevel (log (N : ℝ)))) (height : ℝ) :
    let head := commonFrequencyHeadModulus selected
    let fixed := head * pair.j * pair.v
    let value := commonFrequencyHighColumnProduct lengthLower pair.r height
    ‖upperSwitchSelbergSpectralBlockValue N selected pair (upperSwitchSelbergNonprincipalCharacters selected pair)
      (fun χ => value (fun p => χ (p : ZMod (head * pair.primitiveModulus))))‖ ≤
      (((8 * upperSwitchSelbergHeadDensity N) * (commonFrequencyHeadWeight N selected * upperSwitchSelbergWeight pair.r *
        commonFrequencySelbergC pair.v) * upperSwitchSelbergWeight pair.u) / (fixed.totient : ℝ)) *
        ∑ ψ ∈ primitiveFamily pair.u, ∑ ξ : DirichletCharacter ℂ fixed,
          ‖value (fun p => glue fixed pair.u (ξ, ψ) (p : ZMod (fixed * pair.u)))‖ := by
  intro head fixed value
  let middle := pair.j * pair.v
  obtain ⟨_, jMem, uMem, vMem⟩ := UpperSwitchSelbergPair.components_mem admissible
  have jPos : 0 < pair.j := (mem_upperSwitchSelbergIndices.mp jMem).1
  have uPos : 0 < pair.u := (mem_upperSwitchSelbergIndices.mp uMem).1
  have vPos : 0 < pair.v := (mem_upperSwitchSelbergIndices.mp vMem).1
  have headPos : 0 < head := commonFrequency_head_modulus_pos selectedMem
  let : NeZero head := ⟨headPos.ne'⟩
  let : NeZero middle := ⟨(Nat.mul_pos jPos vPos).ne'⟩
  let : NeZero pair.u := ⟨uPos.ne'⟩
  have headDvd := (commonFrequency_head_modulus_dvd selectedMem).trans (by decide : (105 : ℕ) ∣ 210)
  have headJ : head.Coprime pair.j :=
    ((((Nat.coprime_mul_iff_right.mp (mem_upperSwitchSelbergIndices.mp jMem).2.2.2).1).of_dvd_right headDvd).symm)
  have headV : head.Coprime pair.v :=
    ((((Nat.coprime_mul_iff_right.mp (mem_upperSwitchSelbergIndices.mp vMem).2.2.2).1).of_dvd_right headDvd).symm)
  have headMiddle : head.Coprime middle := Nat.coprime_mul_iff_right.mpr ⟨headJ, headV⟩
  have coprimes := UpperSwitchSelbergPair.components_coprime admissible
  have middleU : middle.Coprime pair.u := Nat.coprime_mul_iff_left.mpr ⟨coprimes.2.2.2.1, coprimes.2.2.2.2.2.symm⟩
  have tailEq : pair.primitiveModulus = middle * pair.u := by
    rw [UpperSwitchSelbergPair.primitiveModulus_eq admissible.2.2]
    unfold middle
    ring
  have fixedEq : fixed = head * middle := by unfold fixed middle; ring
  have source := commonFrequency_primitive_crt_group_reordered_le tailEq fixedEq headMiddle middleU
    (fun character => ‖value character‖) (fun _ => norm_nonneg _)
  let characterValue (characters : UpperSwitchSelbergCharacters selected pair) :=
    ‖value (fun p => upperSwitchSelbergGluedCharacter characters (p : ZMod (head * pair.primitiveModulus)))‖
  have nonprincipalSubset : upperSwitchSelbergNonprincipalCharacters selected pair ⊆
      upperSwitchSelbergCharacterFamily selected pair := by
    intro characters member
    simp only [upperSwitchSelbergNonprincipalCharacters, Finset.mem_filter] at member
    exact member.1
  have enlarged := Finset.sum_le_sum_of_subset_of_nonneg
    (f := characterValue) nonprincipalSubset (fun _ _ _ => norm_nonneg _)
  have weighted := upperSwitchSelbergSpectralBlockValue_norm_le selected admissible (upperSwitchSelbergNonprincipalCharacters selected pair)
    (fun χ => value (fun p => χ (p : ZMod (head * pair.primitiveModulus))))
  have full := enlarged.trans (by
    simpa only [upperSwitchSelbergCharacterFamily, characterValue, Finset.sum_product, upperSwitchSelbergGluedCharacter] using source)
  have ampCap := commonFrequency_high_spectralAmplitude_le selectedMem admissible
  have ampNonneg : 0 ≤ upperSwitchSelbergSpectralAmplitude N selected pair := by
    unfold upperSwitchSelbergSpectralAmplitude
    exact mul_nonneg (div_nonneg
      (mul_nonneg (mul_nonneg (by norm_num) (upperSwitchSelbergHeadDensity_pos N).le)
        (commonFrequency_head_weight_nonneg N selected)) (Nat.cast_nonneg _)) (UpperSwitchSelbergPair.weight_nonneg admissible)
  exact weighted.trans (mul_le_mul ampCap full (Finset.sum_nonneg (fun _ _ => norm_nonneg _)) (ampNonneg.trans ampCap))

#print axioms commonFrequency_high_spectral_block_le

end

end ChenSections.MiddleRevised
