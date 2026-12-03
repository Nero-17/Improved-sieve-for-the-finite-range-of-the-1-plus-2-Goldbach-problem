import ChenSections.MiddleRevisedCentralFrequencyLowCount

namespace ChenSections.MiddleRevised

open Finset Real

noncomputable section

/-- The physical low-conductor condition on the first free factor. -/
def commonFrequencyLowConductorU (D : ℕ) (cut scale : ℝ) (j v : ℕ) : Finset ℕ :=
  (commonFrequencyCoprimePrefix (scale / (j : ℝ))).filter
    (fun u => (u : ℝ) * sqrt ((D * j * v : ℕ) : ℝ) ≤ cut)

theorem commonFrequency_lowU_eq_coprimePrefix {D j v : ℕ} {cut scale : ℝ}
    (DPositive : 0 < D) (jPositive : 0 < j) (vPositive : 0 < v) :
    commonFrequencyLowConductorU D cut scale j v =
      commonFrequencyCoprimePrefix (min (scale / (j : ℝ)) (cut / sqrt ((D * j * v : ℕ) : ℝ))) := by
  have productPositive : (0 : ℝ) < ((D * j * v : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (Nat.mul_pos DPositive jPositive) vPositive
  have sqrtPositive := sqrt_pos.mpr productPositive
  ext u
  simp only [commonFrequencyLowConductorU, mem_filter, mem_commonFrequencyCoprimePrefix,
    le_min_iff, ← le_div_iff₀ sqrtPositive]
  tauto

/-- The actual level and low-conductor support with the pairwise coprimality,
squarefree and `N`-dependent exclusions relaxed. -/
def commonFrequencyLowTripleCount (D : ℕ) (cut scale : ℝ) : ℝ :=
  ∑ j ∈ commonFrequencyCoprimePrefix scale,
    ∑ v ∈ commonFrequencyCoprimePrefix (scale / (j : ℝ)),
      ((commonFrequencyLowConductorU D cut scale j v).card : ℝ)

private theorem cut_split_scale {D j : ℕ} {cut scale : ℝ} (DPositive : 0 < D)
    (jPositive : 0 < j) (scaleNonnegative : 0 ≤ scale) :
    cut / sqrt ((D * j : ℕ) : ℝ) * sqrt (scale / (j : ℝ)) =
      cut * sqrt (scale / (D : ℝ)) / (j : ℝ) := by
  have DRoot := (sqrt_pos.mpr (Nat.cast_pos.mpr DPositive)).ne'
  have jRoot := (sqrt_pos.mpr (Nat.cast_pos.mpr jPositive)).ne'
  rw [Nat.cast_mul, sqrt_mul (Nat.cast_nonneg D), sqrt_div scaleNonnegative, sqrt_div scaleNonnegative]
  calc
    _ = cut * (sqrt scale / sqrt (D : ℝ)) / (sqrt (j : ℝ) * sqrt (j : ℝ)) := by
      field_simp [DRoot, jRoot]
    _ = _ := by rw [← pow_two, sq_sqrt (Nat.cast_nonneg j)]

private theorem lowTripleCount_per_j_le {D j : ℕ} {cut scale : ℝ}
    (DPositive : 0 < D) (jPositive : 0 < j) (cutNonnegative : 0 ≤ cut)
    (scaleNonnegative : 0 ≤ scale) :
    (∑ v ∈ commonFrequencyCoprimePrefix (scale / (j : ℝ)),
      ((commonFrequencyLowConductorU D cut scale j v).card : ℝ)) ≤
      (2 * (8 / 35) ^ 2 * cut * sqrt (scale / (D : ℝ)) +
          2 * (8 / 35) * (53 / 35) * scale) / (j : ℝ) + (53 / 35) ^ 2 := by
  let upper := scale / (j : ℝ)
  let ray := cut / sqrt ((D * j : ℕ) : ℝ)
  have upperNonnegative : 0 ≤ upper := div_nonneg scaleNonnegative (Nat.cast_nonneg j)
  have rayNonnegative : 0 ≤ ray := div_nonneg cutNonnegative (sqrt_nonneg _)
  have factor (v : ℕ) :
      cut / sqrt ((D * j * v : ℕ) : ℝ) = ray / sqrt (v : ℝ) := by
    rw [Nat.cast_mul, sqrt_mul (Nat.cast_nonneg (D * j)), div_div]
  have compare (v : ℕ) (member : v ∈ commonFrequencyCoprimePrefix upper) :
      ((commonFrequencyLowConductorU D cut scale j v).card : ℝ) ≤
        (8 / 35) * min upper (ray / sqrt (v : ℝ)) + (53 / 35) := by
    rw [commonFrequency_lowU_eq_coprimePrefix DPositive jPositive
      (mem_commonFrequencyCoprimePrefix.mp member).1, factor]
    exact commonFrequency_coprimePrefix_card_le
      (le_min upperNonnegative (div_nonneg rayNonnegative (sqrt_nonneg _)))
  have weighted := commonFrequency_coprimePrefix_min_sqrt_le upperNonnegative rayNonnegative
  have count := commonFrequency_coprimePrefix_card_le upperNonnegative
  calc
    _ ≤ ∑ v ∈ commonFrequencyCoprimePrefix upper, ((8 / 35) * min upper (ray / sqrt (v : ℝ)) + 53 / 35) :=
      sum_le_sum compare
    _ = (8 / 35) * (∑ v ∈ commonFrequencyCoprimePrefix upper, min upper (ray / sqrt (v : ℝ))) +
        (53 / 35) * ((commonFrequencyCoprimePrefix upper).card : ℝ) := by
      rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
      ring
    _ ≤ (8 / 35) * (2 * (8 / 35) * ray * sqrt upper + (53 / 35) * upper) +
        (53 / 35) * ((8 / 35) * upper + (53 / 35)) :=
      add_le_add (mul_le_mul_of_nonneg_left weighted (by norm_num))
        (mul_le_mul_of_nonneg_left count (by norm_num))
    _ = _ := by
      have split : ray * sqrt upper = cut * sqrt (scale / (D : ℝ)) / (j : ℝ) :=
        cut_split_scale DPositive jPositive scaleNonnegative
      rw [mul_assoc (2 * (8 / 35 : ℝ)), split]
      dsimp only [upper]
      ring

/-- Two mod-210 prefix counts give the low-conductor estimate at a fixed
common principal factor. The harmonic bound may be taken at the full level. -/
theorem commonFrequency_lowTripleCount_le {D : ℕ} {cut scale harmonic : ℝ}
    (DPositive : 0 < D) (cutNonnegative : 0 ≤ cut) (scaleNonnegative : 0 ≤ scale)
    (harmonicBound : upperSwitchSelbergCoprimeHarmonic scale ≤ harmonic) :
    commonFrequencyLowTripleCount D cut scale ≤
      2 * (8 / 35) ^ 2 * cut * sqrt (scale / (D : ℝ)) * harmonic +
        (2 * (8 / 35) * (53 / 35) * harmonic + (53 / 35) ^ 2) * scale := by
  let main := 2 * (8 / 35) ^ 2 * cut * sqrt (scale / (D : ℝ)) + 2 * (8 / 35) * (53 / 35) * scale
  have mainNonnegative : 0 ≤ main := by unfold main; positivity
  have distribute :
      (∑ j ∈ commonFrequencyCoprimePrefix scale, main / (j : ℝ)) =
        main * upperSwitchSelbergCoprimeHarmonic scale := by
    rw [← commonFrequency_coprimePrefix_sum_reciprocal, mul_sum]
    exact sum_congr rfl fun _ _ => (mul_one_div _ _).symm
  unfold commonFrequencyLowTripleCount
  calc
    _ ≤ ∑ j ∈ commonFrequencyCoprimePrefix scale, (main / (j : ℝ) + (53 / 35) ^ 2) :=
      sum_le_sum fun j member => lowTripleCount_per_j_le DPositive
        (mem_commonFrequencyCoprimePrefix.mp member).1 cutNonnegative scaleNonnegative
    _ = main * upperSwitchSelbergCoprimeHarmonic scale +
        (53 / 35) ^ 2 * ((commonFrequencyCoprimePrefix scale).card : ℝ) := by
      rw [sum_add_distrib, distribute, sum_const, nsmul_eq_mul]
      ring
    _ ≤ main * harmonic + (53 / 35) ^ 2 * scale :=
      add_le_add (mul_le_mul_of_nonneg_left harmonicBound mainNonnegative)
        (mul_le_mul_of_nonneg_left (commonFrequency_coprimePrefix_card_le_bound scaleNonnegative) (by norm_num))
    _ = _ := by unfold main; ring

/-- The closed harmonic majorant at the full Selberg level. -/
def commonFrequencyHarmonicUpper (level : ℝ) : ℝ :=
  (8 / 35) * (log level + 2.547) + 106 / (35 * level)

theorem commonFrequency_coprimeHarmonic_mono : Monotone upperSwitchSelbergCoprimeHarmonic := by
  intro lower upper ordered
  rw [← commonFrequency_coprimePrefix_sum_reciprocal, ← commonFrequency_coprimePrefix_sum_reciprocal]
  apply sum_le_sum_of_subset_of_nonneg
  · intro n member
    obtain ⟨positive, bound, coprime⟩ := mem_commonFrequencyCoprimePrefix.mp member
    exact mem_commonFrequencyCoprimePrefix.mpr ⟨positive, bound.trans ordered, coprime⟩
  · intro n _ _
    positivity

theorem commonFrequency_coprimeHarmonic_le {level : ℝ} (levelPositive : 0 < level) :
    upperSwitchSelbergCoprimeHarmonic level ≤ commonFrequencyHarmonicUpper level := by
  unfold commonFrequencyHarmonicUpper
  linarith only [(abs_le.mp (upperSwitchSelbergCoprimeHarmonic_error_sharp levelPositive)).2,
    upperSwitchSelbergHarmonicOffset_bounds.2]

theorem commonFrequency_harmonicUpper_ge_one {level : ℝ} (levelLower : 1 ≤ level) :
    1 ≤ commonFrequencyHarmonicUpper level := by
  have oneMember : 1 ∈ commonFrequencyCoprimePrefix level :=
    mem_commonFrequencyCoprimePrefix.mpr ⟨by decide, by simpa using levelLower, by simp⟩
  refine le_trans ?_ (commonFrequency_coprimeHarmonic_le (zero_lt_one.trans_le levelLower))
  rw [← commonFrequency_coprimePrefix_sum_reciprocal]
  simpa using (single_le_sum (f := fun n : ℕ => 1 / (n : ℝ)) (fun _ _ => by positivity) oneMember)

#print axioms commonFrequency_lowU_eq_coprimePrefix
#print axioms commonFrequency_lowTripleCount_le
#print axioms commonFrequency_coprimeHarmonic_le

end

end ChenSections.MiddleRevised
