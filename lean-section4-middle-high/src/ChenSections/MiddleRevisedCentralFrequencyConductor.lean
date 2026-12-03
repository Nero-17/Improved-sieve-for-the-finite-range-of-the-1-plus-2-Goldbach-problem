import ChenSections.MiddleRevisedCentralFrequencyColumns
import ChenSections.MiddleRevisedCentralSelbergPhysical

namespace ChenSections.MiddleRevised

open Real

noncomputable section

/-- The level bound for the factor fixed before separating the long prime columns. -/
theorem commonFrequency_head_middle_le {L : ℝ} {D r j v : ℕ} (head : D ∣ 105) (rPos : 0 < r)
    (vLevel : ((r * j * v : ℕ) : ℝ) ≤ upperSwitchSelbergLevel L) :
    ((D * j * v : ℕ) : ℝ) ≤ 105 * upperSwitchSelbergLevel L := by
  have headLe : (D : ℝ) ≤ 105 := by exact_mod_cast Nat.le_of_dvd (by decide : 0 < 105) head
  have rOne : (1 : ℝ) ≤ r := by exact_mod_cast Nat.succ_le_of_lt rPos
  have tailLevel : (j : ℝ) * v ≤ upperSwitchSelbergLevel L := by
    calc
      _ ≤ (r : ℝ) * ((j : ℝ) * v) := le_mul_of_one_le_left (by positivity) rOne
      _ = ((r * j * v : ℕ) : ℝ) := by push_cast; ring
      _ ≤ _ := vLevel
  calc
    _ = (D : ℝ) * ((j : ℝ) * v) := by push_cast; ring
    _ ≤ _ := mul_le_mul headLe tailLevel (by positivity) (by norm_num)

/-- The conductor in the low range is bounded by the exact logarithm cutoff in R009. -/
theorem commonFrequency_low_conductor_le {L : ℝ} {D r j u v f : ℕ} (head : D ∣ 105) (rPos : 0 < r)
    (physicalPos : 0 < D * j * u * v) (conductor : f ∣ D * j * u * v)
    (vLevel : ((r * j * v : ℕ) : ℝ) ≤ upperSwitchSelbergLevel L)
    (below : (u : ℝ) * sqrt ((D * j * v : ℕ) : ℝ) ≤ commonFrequencyCut L) :
    (f : ℝ) ≤ commonFrequencyCut L * sqrt (105 * upperSwitchSelbergLevel L) := by
  have modulusLe := commonFrequency_head_middle_le head rPos vLevel
  have cutNonneg : 0 ≤ commonFrequencyCut L := by unfold commonFrequencyCut; positivity
  calc
    _ ≤ ((D * j * u * v : ℕ) : ℝ) := Nat.cast_le.mpr (Nat.le_of_dvd physicalPos conductor)
    _ = ((u : ℝ) * sqrt ((D * j * v : ℕ) : ℝ)) * sqrt ((D * j * v : ℕ) : ℝ) := by
      rw [mul_assoc (u : ℝ), mul_self_sqrt (Nat.cast_nonneg _)]
      push_cast
      ring
    _ ≤ commonFrequencyCut L * sqrt ((D * j * v : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_right below (sqrt_nonneg _)
    _ ≤ _ := mul_le_mul_of_nonneg_left (sqrt_le_sqrt modulusLe) cutNonneg

/-- The physical modulus of either range is bounded by the square of the level. -/
theorem commonFrequency_physical_modulus_le {L : ℝ} {r j u v : ℕ}
    (rjPos : 0 < r * j) (uLevel : ((r * j * u : ℕ) : ℝ) ≤ upperSwitchSelbergLevel L)
    (vLevel : ((r * j * v : ℕ) : ℝ) ≤ upperSwitchSelbergLevel L) :
    ((105 * r * j * u * v : ℕ) : ℝ) ≤ 105 * upperSwitchSelbergLevel L ^ 2 := by
  have commonOne : (1 : ℝ) ≤ (r : ℝ) * j := by exact_mod_cast Nat.succ_le_of_lt rjPos
  have levelNonneg : 0 ≤ upperSwitchSelbergLevel L := by unfold upperSwitchSelbergLevel; positivity
  have productBound : ((r * j * u : ℕ) : ℝ) * ((r * j * v : ℕ) : ℝ) ≤ upperSwitchSelbergLevel L ^ 2 := by
    rw [pow_two]
    exact mul_le_mul uLevel vLevel (Nat.cast_nonneg _) levelNonneg
  calc
    _ = 105 * ((r : ℝ) * j * u * v) := by push_cast; ring
    _ ≤ 105 * (((r : ℝ) * j * u * v) * ((r : ℝ) * j)) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by positivity) commonOne) (by norm_num)
    _ = 105 * (((r * j * u : ℕ) : ℝ) * ((r * j * v : ℕ) : ℝ)) := by push_cast; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left productBound (by norm_num)

/-- The separation between the cut and the scale of all fixed moduli. -/
theorem commonFrequency_cut_gt_nine_thousand_sqrt_level {L : ℝ} (lengthLower : 90 ≤ L) :
    9000 * sqrt (105 * upperSwitchSelbergLevel L) < commonFrequencyCut L := by
  have numeric : (13289062500 : ℝ) < exp (4 + 69 / 320 * L) := by
    calc
      _ < (2.718 : ℝ) ^ 23 * (1 + 13 / 32) := by norm_num
      _ ≤ (exp 1) ^ 23 * exp (13 / 32) := mul_le_mul
        (pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) _)
        (by linarith [add_one_le_exp (13 / 32 : ℝ)]) (by norm_num) (by positivity)
      _ = exp (23 + 13 / 32) := by rw [← exp_nat_mul, ← exp_add]; norm_num
      _ ≤ _ := exp_le_exp.mpr (by linarith)
  have cutSq : commonFrequencyCut L ^ 2 =
      (16 / 25) * (exp (4 + 69 / 320 * L) * upperSwitchSelbergLevel L) := by
    unfold commonFrequencyCut upperSwitchSelbergLevel
    rw [mul_pow, pow_two (exp ((1 - 3 / 32) / 4 * L)), ← exp_add, ← exp_add]
    rw [show (1 - 3 / 32) / 4 * L + (1 - 3 / 32) / 4 * L =
      (4 + 69 / 320 * L) + (19 / 80 * L - 4) by ring]
    norm_num
  have levelPos : 0 < upperSwitchSelbergLevel L := Real.exp_pos _
  have cutPos : 0 < commonFrequencyCut L := by unfold commonFrequencyCut; positivity
  have squareBound : (9000 * sqrt (105 * upperSwitchSelbergLevel L)) ^ 2 < commonFrequencyCut L ^ 2 := by
    rw [mul_pow, sq_sqrt (by positivity), cutSq]
    calc
      _ = (16 / 25) * ((13289062500 : ℝ) * upperSwitchSelbergLevel L) := by ring
      _ < _ := mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right numeric levelPos) (by norm_num)
  by_contra! reverse
  exact (not_le_of_gt squareBound) (pow_le_pow_left₀ cutPos.le reverse _)

/-- The last rational substitution in the low-conductor count. -/
theorem commonFrequency_low_count_factor_le {L H : ℝ} (lengthLower : 90 ≤ L) (harmonicLower : 1 ≤ H) :
    1.307 * (2 * (8 / 35) ^ 2 * H +
      (2 * (8 / 35) * (53 / 35) * H + (53 / 35) ^ 2) *
        (sqrt (105 * upperSwitchSelbergLevel L) / commonFrequencyCut L)) < 0.138 * H := by
  have cutPos : 0 < commonFrequencyCut L := by unfold commonFrequencyCut; positivity
  have ratioLt : sqrt (105 * upperSwitchSelbergLevel L) / commonFrequencyCut L < 1 / 9000 := by
    apply (div_lt_iff₀ cutPos).2
    linarith only [commonFrequency_cut_gt_nine_thousand_sqrt_level lengthLower]
  have harmonicNonneg : 0 ≤ H := zero_le_one.trans harmonicLower
  calc
    _ ≤ 1.307 * (2 * (8 / 35) ^ 2 * H +
        (2 * (8 / 35) * (53 / 35) * H + (53 / 35) ^ 2) * (1 / 9000)) := by
      exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left ratioLt.le (by positivity))) (by norm_num)
    _ < _ := by linarith only [harmonicLower]

#print axioms commonFrequency_low_conductor_le
#print axioms commonFrequency_physical_modulus_le
#print axioms commonFrequency_cut_gt_nine_thousand_sqrt_level
#print axioms commonFrequency_low_count_factor_le

end

end ChenSections.MiddleRevised
