import ChenSections.MiddleRevisedCentralFrequencyHighCauchy
import ChenSections.MiddleRevisedCentralFrequencyHighBlock
import ChenSections.MiddleRevisedCentralSelbergDecomposition

namespace ChenSections.MiddleRevised

open Finset Real Section4Windows PrimitiveCharacters SquarefreeCharacters

noncomputable section

/-- Every actual high Selberg pair lands in the enlarged conductor group used by the large sieve. -/
theorem commonFrequency_highPair_group_mem {N : ℕ} {length : ℝ} {selected : Finset ℕ} {pair : UpperSwitchSelbergPair}
    (selectedMem : selected ∈ upperSwitchSelbergHeadPrimes.powerset)
    (pairMem : pair ∈ upperSwitchSelbergHighPairs N length selected) :
    (⟨selected, pair.r, pair.j, pair.v⟩ : CommonFrequencyHighGroup) ∈ commonFrequencyHighGroups N length ∧
      pair.u ∈ commonFrequencyHighUSet N length (commonFrequencyHeadModulus selected) pair.r pair.j pair.v := by
  let R := upperSwitchSelbergLevel length
  let head := commonFrequencyHeadModulus selected
  obtain ⟨admissible, cut⟩ := upperSwitchSelbergHighPairs_mem.mp pairMem
  obtain ⟨rMem, jMem, uMem, vMem⟩ := UpperSwitchSelbergPair.components_mem admissible
  have rPos : 0 < pair.r := (mem_upperSwitchSelbergIndices.mp rMem).1
  have jPos : 0 < pair.j := (mem_upperSwitchSelbergIndices.mp jMem).1
  have vPos : 0 < pair.v := (mem_upperSwitchSelbergIndices.mp vMem).1
  have headPos : 0 < head := commonFrequency_head_modulus_pos selectedMem
  have jFacts := mem_upperSwitchSelbergIndices.mp jMem
  obtain ⟨jHead, jTail⟩ := Nat.coprime_mul_iff_right.mp jFacts.2.2.2
  have jColumn : pair.j ∈ commonFrequencyHighColumns N length := mem_filter.mpr
    ⟨mem_commonFrequencyCoprimePrefix.mpr ⟨jPos, jFacts.2.1, jHead⟩, jTail⟩
  have factorization := UpperSwitchSelbergPair.factorization admissible
  have uLevel := (mem_upperSwitchSelbergIndices.mp admissible.1).2.1
  have vLevel := (mem_upperSwitchSelbergIndices.mp admissible.2.1).2.1
  rw [factorization.1] at uLevel
  rw [factorization.2] at vLevel
  have denominator : (0 : ℝ) < (pair.r : ℝ) * pair.j := mul_pos (Nat.cast_pos.mpr rPos) (Nat.cast_pos.mpr jPos)
  have uWidth : (pair.u : ℝ) ≤ commonFrequencyGroupWidth R pair.r pair.j :=
    (le_div_iff₀ denominator).mpr (by simpa only [Nat.cast_mul, mul_comm (pair.u : ℝ)] using uLevel)
  have vWidth : (pair.v : ℝ) ≤ commonFrequencyGroupWidth R pair.r pair.j :=
    (le_div_iff₀ denominator).mpr (by simpa only [Nat.cast_mul, mul_comm (pair.v : ℝ)] using vLevel)
  have sqrtPos : 0 < sqrt ((head * pair.j * pair.v : ℕ) : ℝ) :=
    sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.mul_pos (Nat.mul_pos headPos jPos) vPos))
  have lower : commonFrequencyGroupCut length head pair.j pair.v < (pair.u : ℝ) :=
    (div_lt_iff₀ sqrtPos).mpr cut
  have vGroup : pair.v ∈ commonFrequencyHighVSet N length head pair.r pair.j := mem_filter.mpr
    ⟨vMem, vWidth, lower.trans_le uWidth⟩
  have uHead := (Nat.coprime_mul_iff_right.mp (mem_upperSwitchSelbergIndices.mp uMem).2.2.2).1
  have headDivides := (commonFrequency_head_modulus_dvd selectedMem).trans (by decide : (105 : ℕ) ∣ 210)
  have uCoprimeHead : head.Coprime pair.u := (uHead.of_dvd_right headDivides).symm
  have uCoprimeTwo : (2 : ℕ).Coprime pair.u := (uHead.of_dvd_right (by decide : (2 : ℕ) ∣ 210)).symm
  have coprimes := UpperSwitchSelbergPair.components_coprime admissible
  have uCoprimeModulus : (2 * (head * pair.j * pair.v)).Coprime pair.u := Nat.coprime_mul_iff_left.mpr
    ⟨uCoprimeTwo, Nat.coprime_mul_iff_left.mpr
      ⟨Nat.coprime_mul_iff_left.mpr ⟨uCoprimeHead, coprimes.2.2.2.1⟩, coprimes.2.2.2.2.2.symm⟩⟩
  exact ⟨commonFrequency_highGroup_mem.mpr ⟨selectedMem, rMem, jColumn, vGroup⟩,
    mem_filter.mpr ⟨uMem, lower, uWidth, uCoprimeModulus⟩⟩

#print axioms commonFrequency_highPair_group_mem

private def commonFrequency_groupUAmplitude {N : ℕ} (lengthLower : 90 ≤ log (N : ℝ)) (height : ℝ)
    (group : CommonFrequencyHighGroup) (u : ℕ) : ℝ :=
  let head := commonFrequencyHeadModulus group.1
  let fixed := head * group.2.2.1 * group.2.2.2
  (((8 * upperSwitchSelbergHeadDensity N) * commonFrequencyHighGroupWeight N group * upperSwitchSelbergWeight u) /
    (fixed.totient : ℝ)) * ∑ ψ ∈ primitiveFamily u, ∑ ξ : DirichletCharacter ℂ fixed,
      ‖commonFrequencyHighColumnProduct lengthLower group.2.1 height
        (fun p => glue fixed u (ξ, ψ) (p : ZMod (fixed * u)))‖

private theorem commonFrequency_groupUAmplitude_nonneg {N : ℕ} (lengthLower : 90 ≤ log (N : ℝ))
    (height : ℝ) (group : CommonFrequencyHighGroup) (u : ℕ) : 0 ≤ commonFrequency_groupUAmplitude lengthLower height group u := by
  unfold commonFrequency_groupUAmplitude commonFrequencyHighGroupWeight
  have := (upperSwitchSelbergHeadDensity_pos N).le
  have := commonFrequency_head_weight_nonneg N group.1
  have := commonFrequency_selbergC_nonneg group.2.2.2
  have := upperSwitchSelbergWeight_nonneg group.2.1
  have := upperSwitchSelbergWeight_nonneg u
  positivity

private theorem commonFrequency_groupUAmplitude_sum {N : ℕ} (lengthLower : 90 ≤ log (N : ℝ)) (height : ℝ)
    (group : CommonFrequencyHighGroup) (member : group ∈ commonFrequencyHighGroups N (log (N : ℝ))) :
    let head := commonFrequencyHeadModulus group.1
    let r := group.2.1
    let j := group.2.2.1
    let v := group.2.2.2
    (∑ u ∈ commonFrequencyHighUSet N (log (N : ℝ)) head r j v, commonFrequency_groupUAmplitude lengthLower height group u) =
      (8 * upperSwitchSelbergHeadDensity N) * commonFrequencyHighGroupWeight N group *
        commonFrequencyActualHighGroupValue lengthLower head r j v height := by
  intro head r j v
  obtain ⟨selected, row, column, last⟩ := commonFrequency_highGroup_mem.mp member
  have positive := (commonFrequency_highV_bounds (commonFrequency_head_modulus_dvd selected) row column last).1
  unfold commonFrequencyActualHighGroupValue
  rw [dite_eq_left positive]
  unfold commonFrequencyHighGroupValue
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  have exponent : -LowerSwitchedProofMellin.critical height = (-1 / 2 : ℂ) - (height : ℂ) * Complex.I := by
    unfold LowerSwitchedProofMellin.critical
    ring
  unfold commonFrequency_groupUAmplitude commonFrequencyHighColumnProduct
  simp only [norm_mul, primeColumn, exponent, head, r, j, v]
  ring

/-- The signed physical high blocks fit the actual grouped majorant, including the common head normalization. -/
theorem commonFrequency_physical_high_blocks_le {N : ℕ} (lengthLower : 90 ≤ log (N : ℝ)) (height : ℝ) :
    let length := log (N : ℝ)
    (∑ selected ∈ upperSwitchSelbergHeadPrimes.powerset, ∑ pair ∈ upperSwitchSelbergHighPairs N length selected,
      ‖upperSwitchSelbergSpectralBlockValue N selected pair (upperSwitchSelbergNonprincipalCharacters selected pair)
        (fun χ => commonFrequencyHighColumnProduct lengthLower pair.r height (fun p => χ p))‖) ≤
      (8 * upperSwitchSelbergHeadDensity N) * (∑ group ∈ commonFrequencyHighGroups N length,
        commonFrequencyHighGroupWeight N group * commonFrequencyActualHighGroupValue lengthLower
          (commonFrequencyHeadModulus group.1) group.2.1 group.2.2.1 group.2.2.2 height) := by
  intro length
  classical
  let input := upperSwitchSelbergHeadPrimes.powerset.sigma (fun selected => upperSwitchSelbergHighPairs N length selected)
  let output := (commonFrequencyHighGroups N length).sigma (fun group => commonFrequencyHighUSet N length
    (commonFrequencyHeadModulus group.1) group.2.1 group.2.2.1 group.2.2.2)
  let index (source : Σ _ : Finset ℕ, UpperSwitchSelbergPair) : Σ _ : CommonFrequencyHighGroup, ℕ :=
    ⟨⟨source.1, source.2.r, source.2.j, source.2.v⟩, source.2.u⟩
  let measured (source : Σ _ : Finset ℕ, UpperSwitchSelbergPair) : ℝ :=
    ‖upperSwitchSelbergSpectralBlockValue N source.1 source.2 (upperSwitchSelbergNonprincipalCharacters source.1 source.2)
      (fun χ => commonFrequencyHighColumnProduct lengthLower source.2.r height (fun p => χ p))‖
  let weight (target : Σ _ : CommonFrequencyHighGroup, ℕ) := commonFrequency_groupUAmplitude lengthLower height target.1 target.2
  have inOutput (source : Σ _ : Finset ℕ, UpperSwitchSelbergPair) (member : source ∈ input) : index source ∈ output := by
    obtain ⟨head, pair⟩ := Finset.mem_sigma.mp member
    exact Finset.mem_sigma.mpr (commonFrequency_highPair_group_mem head pair)
  have injection : Set.InjOn index input := by
    rintro ⟨selected, pair⟩ firstMem ⟨other, second⟩ secondMem equal
    have headEq : selected = other := congrArg (fun target : Σ _ : CommonFrequencyHighGroup, ℕ => target.1.1) equal
    subst other
    have rowEq : pair.r = second.r := congrArg (fun target : Σ _ : CommonFrequencyHighGroup, ℕ => target.1.2.1) equal
    have colEq : pair.j = second.j := congrArg (fun target : Σ _ : CommonFrequencyHighGroup, ℕ => target.1.2.2.1) equal
    have lastEq : pair.v = second.v := congrArg (fun target : Σ _ : CommonFrequencyHighGroup, ℕ => target.1.2.2.2) equal
    have primEq : pair.u = second.u := congrArg (fun target : Σ _ : CommonFrequencyHighGroup, ℕ => target.2) equal
    have firstPair := (Finset.mem_sigma.mp firstMem).2
    have secondPair := (Finset.mem_sigma.mp secondMem).2
    have pairEq := upperSwitchSelbergPairs_injOn N (upperSwitchSelbergLevel length)
      (mem_upperSwitchSelbergPairs.mpr (upperSwitchSelbergHighPairs_mem.mp firstPair).1)
      (mem_upperSwitchSelbergPairs.mpr (upperSwitchSelbergHighPairs_mem.mp secondPair).1)
      (show (pair.r, pair.j, pair.v, pair.u) = (second.r, second.j, second.v, second.u) by rw [rowEq, colEq, lastEq, primEq])
    cases pairEq
    rfl
  have inclusion : input.image index ⊆ output := by
    intro target member
    obtain ⟨source, original, rfl⟩ := Finset.mem_image.mp member
    exact inOutput source original
  change (∑ selected ∈ upperSwitchSelbergHeadPrimes.powerset,
    ∑ pair ∈ upperSwitchSelbergHighPairs N length selected, measured ⟨selected, pair⟩) ≤ _
  calc
    _ = ∑ source ∈ input, measured source := by simp only [input, Finset.sum_sigma]
    _ ≤ ∑ source ∈ input, weight (index source) := by
      apply Finset.sum_le_sum
      intro source member
      obtain ⟨selected, pairMem⟩ := Finset.mem_sigma.mp member
      exact commonFrequency_high_spectral_block_le lengthLower selected (upperSwitchSelbergHighPairs_mem.mp pairMem).1 height
    _ = ∑ target ∈ input.image index, weight target := (Finset.sum_image injection).symm
    _ ≤ ∑ target ∈ output, weight target := Finset.sum_le_sum_of_subset_of_nonneg inclusion
      (fun target _ _ => commonFrequency_groupUAmplitude_nonneg lengthLower height target.1 target.2)
    _ = _ := by
      unfold output weight
      rw [Finset.sum_sigma, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro group member
      rw [commonFrequency_groupUAmplitude_sum lengthLower height group member, mul_assoc]

#print axioms commonFrequency_physical_high_blocks_le

end

end ChenSections.MiddleRevised
