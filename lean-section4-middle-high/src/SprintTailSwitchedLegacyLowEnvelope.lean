import ChenSections.MiddleRevisedCentralFrequencyLowPhysical
import ChenSections.MiddleRevisedCentralFrequencyLowBound
import ChenSections.MiddleRevisedCentralFrequencyConductor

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
theorem sprintTailSwitched_legacyLowEnvelope_le {N : ℕ} {length bound : ℝ} (lengthLower : 90 ≤ length)
    (boundNonnegative : 0 ≤ bound)
    (value : ∀ selected : Finset ℕ, ∀ pair : UpperSwitchSelbergPair,
      DirichletCharacter ℂ (commonFrequencyHeadModulus selected * pair.primitiveModulus) → ℂ)
    (pointwise : ∀ selected ∈ upperSwitchSelbergHeadPrimes.powerset,
      ∀ pair ∈ upperSwitchSelbergLowPairs N length selected,
        ∀ characters ∈ upperSwitchSelbergNonprincipalCharacters selected pair,
          ‖value selected pair (upperSwitchSelbergGluedCharacter characters)‖ ≤ bound) :
    (∑ selected ∈ upperSwitchSelbergHeadPrimes.powerset, ∑ pair ∈ upperSwitchSelbergLowPairs N length selected,
      ‖upperSwitchSelbergSpectralBlockValue N selected pair (upperSwitchSelbergNonprincipalCharacters selected pair)
        (value selected pair)‖) ≤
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
      apply sum_le_sum
      intro selected _
      apply sum_le_sum
      intro pair member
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

private theorem low_character_geometry {N : ℕ} (lengthLower : 90 ≤ log (N : ℝ))
    {selected : Finset ℕ} (selectedIn : selected ∈ upperSwitchSelbergHeadPrimes.powerset)
    {pair : UpperSwitchSelbergPair} (pairIn : pair ∈ upperSwitchSelbergLowPairs N (log (N : ℝ)) selected)
    {characters : UpperSwitchSelbergCharacters selected pair}
    (charactersIn : characters ∈ upperSwitchSelbergNonprincipalCharacters selected pair) :
    let character := upperSwitchSelbergGluedCharacter characters
    0 < commonFrequencyHeadModulus selected * pair.primitiveModulus ∧ 0 < pair.r ∧ 1 < character.conductor ∧
      log ((commonFrequencyHeadModulus selected * pair.primitiveModulus * pair.r : ℕ) : ℝ) ≤
        2 * log (N : ℝ) + log 105 ∧
      log (character.conductor : ℝ) ≤ commonFrequencyLowLogCeiling (log (N : ℝ)) := by
  let length := log (N : ℝ)
  let head := commonFrequencyHeadModulus selected
  let character := upperSwitchSelbergGluedCharacter characters
  obtain ⟨admissible, below⟩ := upperSwitchSelbergLowPairs_mem.mp pairIn
  obtain ⟨rIn, jIn, uIn, vIn⟩ := UpperSwitchSelbergPair.components_mem admissible
  have headPositive : 0 < head := commonFrequency_head_modulus_pos selectedIn
  have headDivides : head ∣ 105 := commonFrequency_head_modulus_dvd selectedIn
  have headUpper : head ≤ 105 := Nat.le_of_dvd (by decide) headDivides
  have rPositive : 0 < pair.r := (mem_upperSwitchSelbergIndices.mp rIn).1
  have jPositive : 0 < pair.j := (mem_upperSwitchSelbergIndices.mp jIn).1
  have uPositive : 0 < pair.u := (mem_upperSwitchSelbergIndices.mp uIn).1
  have vPositive : 0 < pair.v := (mem_upperSwitchSelbergIndices.mp vIn).1
  have modulusPositive : 0 < head * pair.primitiveModulus := Nat.mul_pos headPositive
    (Nat.pos_of_ne_zero (UpperSwitchSelbergPair.primitiveModulus_squarefree admissible).ne_zero)
  let : NeZero (head * pair.primitiveModulus) := ⟨modulusPositive.ne'⟩
  have modulusEq : head * pair.primitiveModulus = head * pair.j * pair.u * pair.v := by
    rw [UpperSwitchSelbergPair.primitiveModulus_eq admissible.2.2]
    ring
  obtain ⟨first, second⟩ := UpperSwitchSelbergPair.factorization admissible
  have uLevel : ((pair.r * pair.j * pair.u : ℕ) : ℝ) ≤ upperSwitchSelbergLevel length :=
    first ▸ (mem_upperSwitchSelbergIndices.mp admissible.1).2.1
  have vLevel : ((pair.r * pair.j * pair.v : ℕ) : ℝ) ≤ upperSwitchSelbergLevel length :=
    second ▸ (mem_upperSwitchSelbergIndices.mp admissible.2.1).2.1
  have physical : (((head * pair.primitiveModulus) * pair.r : ℕ) : ℝ) ≤
      105 * upperSwitchSelbergLevel length ^ 2 := by
    refine le_trans ?_ (commonFrequency_physical_modulus_le (Nat.mul_pos rPositive jPositive) uLevel vLevel)
    rw [modulusEq]
    exact_mod_cast (show (head * pair.j * pair.u * pair.v) * pair.r ≤ 105 * pair.r * pair.j * pair.u * pair.v by
      simpa only [mul_assoc, mul_left_comm, mul_comm] using
        Nat.mul_le_mul_right (pair.r * pair.j * pair.u * pair.v) headUpper)
  have nonprincipal := upperSwitchSelbergNonprincipalCharacters_conductor_ne_one selectedIn
    (mem_upperSwitchSelbergPairs.mpr admissible) charactersIn
  have positive : 0 < character.conductor := Nat.pos_of_ne_zero character.conductor_ne_zero
  have conductor : 1 < character.conductor := by change character.conductor ≠ 1 at nonprincipal; omega
  have conductorDivides : character.conductor ∣ head * pair.j * pair.u * pair.v :=
    modulusEq ▸ character.conductor_dvd_level
  have conductorReal := commonFrequency_low_conductor_le headDivides rPositive
    (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos headPositive jPositive) uPositive) vPositive)
    conductorDivides vLevel below
  exact ⟨modulusPositive, rPositive, conductor,
    commonFrequency_log_physicalModulus_le lengthLower (Nat.mul_pos modulusPositive rPositive) physical,
    (log_le_log (Nat.cast_pos.mpr positive) conductorReal).trans commonFrequency_log_cut_level_le⟩

theorem sprintTailSwitched_legacyLowPrimeEnvelope_le [GeneralizedRiemannHypothesis] {N : ℕ}
    (NPositive : 0 < N) (lengthLower : 105 ≤ log (N : ℝ)) :
    (∑ selected ∈ upperSwitchSelbergHeadPrimes.powerset,
      ∑ pair ∈ upperSwitchSelbergLowPairs N (log (N : ℝ)) selected,
        ‖upperSwitchSelbergSpectralBlockValue N selected pair
          (upperSwitchSelbergNonprincipalCharacters selected pair)
          (commonFrequencyLowPrimeValue ((by norm_num : (90 : ℝ) ≤ 105).trans lengthLower) pair.r)‖) ≤
      (8 * upperSwitchSelbergHeadDensity N) *
        ((sqrt (N : ℝ) * commonFrequencyLowWindowPrice 105 1.83139 0.20756 0.53530 3.592 (log (N : ℝ))) *
          (0.229 * (0.138 * commonFrequencyHarmonicUpper (upperSwitchSelbergLevel (log (N : ℝ))) *
            commonFrequencyCut (log (N : ℝ)) * sqrt (upperSwitchSelbergLevel (log (N : ℝ)))))) := by
  have level := (by norm_num : (90 : ℝ) ≤ 105).trans lengthLower
  refine sprintTailSwitched_legacyLowEnvelope_le level (mul_nonneg (sqrt_nonneg _)
    (commonFrequency_lowWindowPrice_nonneg (by norm_num) level (by norm_num) (by norm_num))) _ ?_
  intro selected selectedIn pair pairIn characters charactersIn
  obtain ⟨modulusPositive, rPositive, conductor, modulusUpper, conductorUpper⟩ :=
    low_character_geometry level selectedIn pairIn charactersIn
  let : NeZero (commonFrequencyHeadModulus selected * pair.primitiveModulus) := ⟨modulusPositive.ne'⟩
  exact commonFrequency_lowPrimeValue_oneHundredFive_le (upperSwitchSelbergGluedCharacter characters) conductor
    NPositive rPositive lengthLower modulusUpper conductorUpper

#print axioms sprintTailSwitched_legacyLowPrimeEnvelope_le

end

end ChenSections.MiddleRevised
