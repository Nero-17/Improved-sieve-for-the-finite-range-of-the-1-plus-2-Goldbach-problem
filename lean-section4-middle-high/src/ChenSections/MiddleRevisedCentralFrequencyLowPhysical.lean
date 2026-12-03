import ChenSections.MiddleRevisedCentralFrequencyLowPackets
import ChenSections.MiddleRevisedCentralFrequencyPrimitiveMass
import ChenSections.MiddleRevisedCentralSelbergDecomposition

namespace ChenSections.MiddleRevised

open Finset PrimitiveCharacters Real

noncomputable section

private theorem low_tail_mass {N : ℕ} {level : ℝ} {pair : UpperSwitchSelbergPair}
    (admissible : pair.IsAdmissible N level) :
    pair.weight * ((primitiveFamily pair.primitiveModulus).card : ℝ) ≤ upperSwitchSelbergWeight pair.r := by
  obtain ⟨_, jIn, uIn, vIn⟩ := UpperSwitchSelbergPair.components_mem admissible
  have coprime {d : ℕ} (member : d ∈ upperSwitchSelbergIndices N level) : d.Coprime 210 :=
    (mem_upperSwitchSelbergIndices.mp member).2.2.2.of_dvd_right (dvd_mul_right 210 N)
  have primitiveCoprime : pair.primitiveModulus.Coprime 210 := by
    rw [UpperSwitchSelbergPair.primitiveModulus_eq admissible.2.2, Nat.coprime_mul_iff_left, Nat.coprime_mul_iff_left]
    exact ⟨⟨coprime jIn, coprime uIn⟩, coprime vIn⟩
  have mass := commonFrequency_primitiveMass_eq_one (UpperSwitchSelbergPair.primitiveModulus_squarefree admissible)
    primitiveCoprime
  unfold UpperSwitchSelbergPair.weight
  calc
    _ = upperSwitchSelbergWeight pair.r *
        ((upperSwitchSelbergWeight pair.primitiveModulus * ((primitiveFamily pair.primitiveModulus).card : ℝ)) *
          ∏ p ∈ pair.selected, (1 - 1 / ((p : ℝ) - 2))) := by ring
    _ ≤ _ := by
      rw [mass, one_mul, ← UpperSwitchSelbergPair.reconstruct_selected admissible]
      exact mul_le_of_le_one_right (upperSwitchSelbergWeight_nonneg pair.r)
        (commonFrequency_sharedPrimitiveFactor_bounds (coprime jIn)).2

/-- The signed low spectral part of the physical sieve square is controlled by
the characterwise bound, with the actual head normalization. -/
theorem commonFrequency_lowSpectralBlocks_norm_le {N : ℕ} {length bound : ℝ} (lengthLower : 90 ≤ length)
    (boundNonnegative : 0 ≤ bound)
    (value : ∀ selected : Finset ℕ, ∀ pair : UpperSwitchSelbergPair,
      DirichletCharacter ℂ (commonFrequencyHeadModulus selected * pair.primitiveModulus) → ℂ)
    (pointwise : ∀ selected ∈ upperSwitchSelbergHeadPrimes.powerset,
      ∀ pair ∈ upperSwitchSelbergLowPairs N length selected,
        ∀ characters ∈ upperSwitchSelbergNonprincipalCharacters selected pair,
          ‖value selected pair (upperSwitchSelbergGluedCharacter characters)‖ ≤ bound) :
    ‖∑ selected ∈ upperSwitchSelbergHeadPrimes.powerset, ∑ pair ∈ upperSwitchSelbergLowPairs N length selected,
      upperSwitchSelbergSpectralBlockValue N selected pair (upperSwitchSelbergNonprincipalCharacters selected pair)
        (value selected pair)‖ ≤
      (8 * upperSwitchSelbergHeadDensity N) * (bound *
        (0.229 * (0.138 * commonFrequencyHarmonicUpper (upperSwitchSelbergLevel length) *
          commonFrequencyCut length * sqrt (upperSwitchSelbergLevel length)))) := by
  classical
  let cost (selected : Finset ℕ) (pair : UpperSwitchSelbergPair) :=
    (pair.weight / ((commonFrequencyHeadModulus selected).totient : ℝ)) *
      ∑ characters ∈ upperSwitchSelbergNonprincipalCharacters selected pair,
        ‖value selected pair (upperSwitchSelbergGluedCharacter characters)‖
  have weighted := commonFrequency_lowConductorHeadPacketSum_le (N := N) lengthLower
    (upperSwitchSelbergLowPairs N length) UpperSwitchSelbergPair.r UpperSwitchSelbergPair.j
    UpperSwitchSelbergPair.v UpperSwitchSelbergPair.u cost boundNonnegative
  have totalBound := weighted (fun selected _ => (upperSwitchSelbergPairs_injOn N (upperSwitchSelbergLevel length)).mono
    (fun _ member => mem_upperSwitchSelbergPairs.mpr (upperSwitchSelbergLowPairs_mem.mp member).1))
  specialize totalBound (fun selected _ pair member => by
    obtain ⟨admissible, below⟩ := upperSwitchSelbergLowPairs_mem.mp member
    obtain ⟨rIn, jIn, uIn, vIn⟩ := UpperSwitchSelbergPair.components_mem admissible
    obtain ⟨uLevel, vLevel⟩ := UpperSwitchSelbergPair.factorization admissible
    have withinU := (mem_upperSwitchSelbergIndices.mp admissible.1).2.1
    have withinV := (mem_upperSwitchSelbergIndices.mp admissible.2.1).2.1
    rw [uLevel] at withinU
    rw [vLevel] at withinV
    have positive {d : ℕ} (member : d ∈ upperSwitchSelbergIndices N (upperSwitchSelbergLevel length)) : 0 < d :=
      (mem_upperSwitchSelbergIndices.mp member).1
    have coprime {d : ℕ} (member : d ∈ upperSwitchSelbergIndices N (upperSwitchSelbergLevel length)) : d.Coprime 210 :=
      (mem_upperSwitchSelbergIndices.mp member).2.2.2.of_dvd_right (dvd_mul_right 210 N)
    exact ⟨rIn, commonFrequency_lowTriple_cover (positive rIn) (positive jIn) (positive uIn)
      (positive vIn) (coprime jIn) (coprime uIn) (coprime vIn) withinU withinV below⟩)
  specialize totalBound (fun selected selectedIn pair pairIn => by
    have admissible := (upperSwitchSelbergLowPairs_mem.mp pairIn).1
    have headPositive := commonFrequency_head_modulus_pos selectedIn
    let : NeZero (commonFrequencyHeadModulus selected) := ⟨headPositive.ne'⟩
    let D := commonFrequencyHeadModulus selected
    have phiPositive : (0 : ℝ) < D.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr headPositive)
    have weightNonnegative := UpperSwitchSelbergPair.weight_nonneg admissible
    have sumUpper : (∑ characters ∈ upperSwitchSelbergNonprincipalCharacters selected pair,
        ‖value selected pair (upperSwitchSelbergGluedCharacter characters)‖) ≤
        (D.totient : ℝ) * ((primitiveFamily pair.primitiveModulus).card : ℝ) * bound := by
      calc
        _ ≤ ∑ _characters ∈ upperSwitchSelbergNonprincipalCharacters selected pair, bound :=
          sum_le_sum (pointwise selected selectedIn pair pairIn)
        _ ≤ ∑ _characters ∈ upperSwitchSelbergCharacterFamily selected pair, bound :=
          sum_le_sum_of_subset_of_nonneg (fun characters member => by
            simp only [upperSwitchSelbergNonprincipalCharacters, mem_filter] at member
            exact member.1) (fun _ _ _ => boundNonnegative)
        _ = _ := by
          simp only [upperSwitchSelbergCharacterFamily, sum_const, nsmul_eq_mul, card_product, card_univ,
            ← Nat.card_eq_fintype_card, DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity, Nat.cast_mul, D]
    unfold cost
    calc
      _ ≤ (pair.weight / (D.totient : ℝ)) * ((D.totient : ℝ) * ((primitiveFamily pair.primitiveModulus).card : ℝ) * bound) :=
        mul_le_mul_of_nonneg_left sumUpper (div_nonneg weightNonnegative phiPositive.le)
      _ = (pair.weight * ((primitiveFamily pair.primitiveModulus).card : ℝ)) * bound := by
        field_simp [phiPositive.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_right (low_tail_mass admissible) boundNonnegative)
  calc
    _ ≤ ∑ selected ∈ upperSwitchSelbergHeadPrimes.powerset,
        ∑ pair ∈ upperSwitchSelbergLowPairs N length selected,
          upperSwitchSelbergSpectralAmplitude N selected pair *
            ∑ characters ∈ upperSwitchSelbergNonprincipalCharacters selected pair,
              ‖value selected pair (upperSwitchSelbergGluedCharacter characters)‖ := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun selected _ => ?_)
      refine (norm_sum_le _ _).trans (sum_le_sum fun pair member => ?_)
      exact upperSwitchSelbergSpectralBlockValue_norm_le selected (upperSwitchSelbergLowPairs_mem.mp member).1 _ _
    _ = (8 * upperSwitchSelbergHeadDensity N) *
        (∑ selected ∈ upperSwitchSelbergHeadPrimes.powerset,
          commonFrequencyHeadWeight N selected * ∑ pair ∈ upperSwitchSelbergLowPairs N length selected, cost selected pair) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro selected _
      rw [mul_sum, mul_sum]
      apply sum_congr rfl
      intro pair _
      unfold upperSwitchSelbergSpectralAmplitude cost
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left totalBound (mul_nonneg (by norm_num) (upperSwitchSelbergHeadDensity_pos N).le)

#print axioms commonFrequency_lowSpectralBlocks_norm_le

end

end ChenSections.MiddleRevised
