import ChenSections.MiddleRevisedCentralFrequencyLowTriples
import ChenSections.MiddleRevisedCentralFrequencyLowWeights

namespace ChenSections.MiddleRevised

open Finset Real

noncomputable section

/-- Both original Selberg level restrictions and the physical cutoff imply
membership in the nested low-conductor prefixes. -/
theorem commonFrequency_lowTriple_cover {L : ℝ} {D r j u v : ℕ}
    (rPositive : 0 < r) (jPositive : 0 < j) (uPositive : 0 < u) (vPositive : 0 < v)
    (jCoprime : j.Coprime 210) (uCoprime : u.Coprime 210) (vCoprime : v.Coprime 210)
    (uLevel : ((r * j * u : ℕ) : ℝ) ≤ upperSwitchSelbergLevel L)
    (vLevel : ((r * j * v : ℕ) : ℝ) ≤ upperSwitchSelbergLevel L)
    (below : (u : ℝ) * sqrt ((D * j * v : ℕ) : ℝ) ≤ commonFrequencyCut L) :
    j ∈ commonFrequencyCoprimePrefix (upperSwitchSelbergLevel L / (r : ℝ)) ∧
      v ∈ commonFrequencyCoprimePrefix (upperSwitchSelbergLevel L / (r : ℝ) / (j : ℝ)) ∧
        u ∈ commonFrequencyLowConductorU D (commonFrequencyCut L)
          (upperSwitchSelbergLevel L / (r : ℝ)) j v := by
  have rReal : (0 : ℝ) < r := Nat.cast_pos.mpr rPositive
  have jReal : (0 : ℝ) < j := Nat.cast_pos.mpr jPositive
  have within {n : ℕ} (bound : ((r * j * n : ℕ) : ℝ) ≤ upperSwitchSelbergLevel L) :
      (n : ℝ) ≤ upperSwitchSelbergLevel L / (r : ℝ) / (j : ℝ) := by
    apply (le_div_iff₀ jReal).mpr
    apply (le_div_iff₀ rReal).mpr
    simpa only [Nat.cast_mul, mul_assoc, mul_left_comm, mul_comm] using bound
  have jLevel : (j : ℝ) ≤ upperSwitchSelbergLevel L / (r : ℝ) := by
    apply (le_div_iff₀ rReal).mpr
    calc
      _ ≤ (j : ℝ) * r * u := le_mul_of_one_le_right (by positivity) (by exact_mod_cast uPositive)
      _ = ((r * j * u : ℕ) : ℝ) := by push_cast; ring
      _ ≤ _ := uLevel
  exact ⟨mem_commonFrequencyCoprimePrefix.mpr ⟨jPositive, jLevel, jCoprime⟩,
    mem_commonFrequencyCoprimePrefix.mpr ⟨vPositive, within vLevel, vCoprime⟩,
    mem_filter.mpr ⟨mem_commonFrequencyCoprimePrefix.mpr ⟨uPositive, within uLevel, uCoprime⟩, below⟩⟩

/-- The low-conductor sum after cancelling the primitive counts on the free
factors and relaxing their squarefree and mutual coprimality restrictions. -/
def commonFrequencyLowConductorMass (N : ℕ) (L : ℝ) (D : ℕ) : ℝ :=
  ∑ r ∈ upperSwitchSelbergIndices N (upperSwitchSelbergLevel L),
    upperSwitchSelbergWeight r *
      commonFrequencyLowTripleCount D (commonFrequencyCut L) (upperSwitchSelbergLevel L / (r : ℝ))

/-- The frozen `0.138` low-conductor count, before summing the head variables
and applying the prime-column bounds. -/
theorem commonFrequency_lowConductorMass_lt {L : ℝ} (N : ℕ) {D : ℕ}
    (lengthLower : 90 ≤ L) (head : D ∣ 105) :
    commonFrequencyLowConductorMass N L D <
      0.138 * commonFrequencyHarmonicUpper (upperSwitchSelbergLevel L) *
        commonFrequencyCut L * sqrt (upperSwitchSelbergLevel L / (D : ℝ)) := by
  let level := upperSwitchSelbergLevel L
  let cut := commonFrequencyCut L
  let harmonic := commonFrequencyHarmonicUpper level
  let main := 2 * (8 / 35) ^ 2 * cut * sqrt (level / (D : ℝ)) * harmonic
  let error := 2 * (8 / 35) * (53 / 35) * harmonic + (53 / 35) ^ 2
  have DPositive : 0 < D := Nat.pos_of_dvd_of_pos head (by decide)
  have DReal : (0 : ℝ) < D := Nat.cast_pos.mpr DPositive
  have DUpper : (D : ℝ) ≤ 105 := by exact_mod_cast Nat.le_of_dvd (by decide : 0 < 105) head
  have levelLower : (1 : ℝ) ≤ level := (by norm_num : (1 : ℝ) ≤ 7).trans
    (upperSwitchSelbergLevel_ge_seven lengthLower)
  have levelPositive : 0 < level := zero_lt_one.trans_le levelLower
  have cutPositive : 0 < cut := by unfold cut commonFrequencyCut; positivity
  have harmonicLower : 1 ≤ harmonic := commonFrequency_harmonicUpper_ge_one levelLower
  have harmonicNonnegative : 0 ≤ harmonic := zero_le_one.trans harmonicLower
  have errorNonnegative : 0 ≤ error := by unfold error; positivity
  have compare (r : ℕ) (member : r ∈ upperSwitchSelbergIndices N level) :
      commonFrequencyLowTripleCount D cut (level / (r : ℝ)) ≤
        (main + error * level) / sqrt (r : ℝ) := by
    have rOne : (1 : ℝ) ≤ r := by exact_mod_cast (mem_upperSwitchSelbergIndices.mp member).1
    have rPositive : (0 : ℝ) < r := zero_lt_one.trans_le rOne
    have scaleNonnegative : 0 ≤ level / (r : ℝ) := div_nonneg levelPositive.le rPositive.le
    have harmonicBound : upperSwitchSelbergCoprimeHarmonic (level / (r : ℝ)) ≤ harmonic :=
      (commonFrequency_coprimeHarmonic_mono (div_le_self levelPositive.le rOne)).trans
        (commonFrequency_coprimeHarmonic_le levelPositive)
    have rootSplit : sqrt (level / (r : ℝ) / (D : ℝ)) = sqrt (level / (D : ℝ)) / sqrt (r : ℝ) := by
      rw [div_div, mul_comm (r : ℝ) (D : ℝ), ← div_div, sqrt_div (div_nonneg levelPositive.le DReal.le)]
    have rootOrder : sqrt (r : ℝ) ≤ r := by
      have squareOrder : (r : ℝ) ≤ (r : ℝ) ^ 2 := by
        rw [pow_two]
        exact le_mul_of_one_le_right rPositive.le rOne
      simpa only [sqrt_sq rPositive.le] using sqrt_le_sqrt squareOrder
    have scaleCompare : level / (r : ℝ) ≤ level / sqrt (r : ℝ) :=
      div_le_div_of_nonneg_left levelPositive.le (sqrt_pos.mpr rPositive) rootOrder
    calc
      _ ≤ 2 * (8 / 35) ^ 2 * cut * sqrt (level / (r : ℝ) / (D : ℝ)) * harmonic +
          error * (level / (r : ℝ)) :=
        commonFrequency_lowTripleCount_le DPositive cutPositive.le scaleNonnegative harmonicBound
      _ ≤ 2 * (8 / 35) ^ 2 * cut * (sqrt (level / (D : ℝ)) / sqrt (r : ℝ)) * harmonic +
          error * (level / sqrt (r : ℝ)) := by
        rw [rootSplit]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left scaleCompare errorNonnegative)
      _ = _ := by unfold main; ring
  have aggregate : 0 ≤ main + error * level := by unfold main; positivity
  have levelFactor : level = sqrt (level / (D : ℝ)) * sqrt ((D : ℝ) * level) := by
    rw [← sqrt_mul (div_nonneg levelPositive.le DReal.le)]
    rw [show level / (D : ℝ) * ((D : ℝ) * level) = level ^ 2 by field_simp]
    exact (sqrt_sq levelPositive.le).symm
  have levelCompare : level ≤ sqrt (level / (D : ℝ)) * sqrt (105 * level) := by
    calc
      _ = _ := levelFactor
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (sqrt_le_sqrt (mul_le_mul_of_nonneg_right DUpper levelPositive.le)) (sqrt_nonneg _)
  have rayPositive : 0 < cut * sqrt (level / (D : ℝ)) :=
    mul_pos cutPositive (sqrt_pos.mpr (div_pos levelPositive DReal))
  change (∑ r ∈ upperSwitchSelbergIndices N level,
    upperSwitchSelbergWeight r * commonFrequencyLowTripleCount D cut (level / (r : ℝ))) <
      0.138 * harmonic * cut * sqrt (level / (D : ℝ))
  calc
    _ ≤ ∑ r ∈ upperSwitchSelbergIndices N level,
        upperSwitchSelbergWeight r * ((main + error * level) / sqrt (r : ℝ)) :=
      sum_le_sum fun r member => mul_le_mul_of_nonneg_left (compare r member) (upperSwitchSelbergWeight_nonneg r)
    _ = (main + error * level) *
        ∑ r ∈ upperSwitchSelbergIndices N level, upperSwitchSelbergWeight r / sqrt (r : ℝ) := by
      rw [mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    _ ≤ 1.307 * (main + error * level) := by
      rw [mul_comm (1.307 : ℝ)]
      exact mul_le_mul_of_nonneg_left (commonFrequency_lowSelbergWeightSum_le N level) aggregate
    _ ≤ 1.307 * (main + error * (sqrt (level / (D : ℝ)) * sqrt (105 * level))) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left levelCompare errorNonnegative))
        (by norm_num)
    _ = (1.307 * (2 * (8 / 35) ^ 2 * harmonic + error * (sqrt (105 * level) / cut))) *
        (cut * sqrt (level / (D : ℝ))) := by
      unfold main
      field_simp [cutPositive.ne']
    _ < (0.138 * harmonic) * (cut * sqrt (level / (D : ℝ))) :=
      mul_lt_mul_of_pos_right (commonFrequency_low_count_factor_le lengthLower harmonicLower) rayPositive
    _ = _ := by ring

#print axioms commonFrequency_lowTriple_cover
#print axioms commonFrequency_lowConductorMass_lt

end

end ChenSections.MiddleRevised
