import ChenSections.UpperErrorTernary.ZeroCount

namespace ChenSections.UpperErrorTernary

theorem sum_inv_sq_le_two (k : ℕ) : ∑ m ∈ Finset.range k, 1 / ((m : ℝ) + 1) ^ 2 ≤ 2 := by
  have h : ∀ j : ℕ, ∑ m ∈ Finset.range (j + 1), 1 / ((m : ℝ) + 1) ^ 2 ≤ 2 - 1 / ((j : ℝ) + 1) := by
    intro j
    induction j with
    | zero => norm_num
    | succ j ih =>
      rw [Finset.sum_range_succ]
      have key : 1 / ((j : ℝ) + 2) ^ 2 ≤ 1 / ((j : ℝ) + 1) - 1 / ((j : ℝ) + 2) := by
        rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      have e : ((j + 1 : ℕ) : ℝ) + 1 = (j : ℝ) + 2 := by push_cast; ring
      rw [e]
      linarith
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have : 0 ≤ 1 / ((j : ℝ) + 1) := by positivity
  linarith [h j]

/-- One step of the telescoping: `(a + b log d)/d ≤ G(d) − G(d − 1) + (b/2)/(d − 1)²` for `d ≥ 2`,
`G(t) = a log t + (b/2) log² t`. -/
theorem log_div_step {a b d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 2 ≤ d) :
    (a + b * Real.log d) / d ≤
      (a * Real.log d + b / 2 * Real.log d ^ 2) - (a * Real.log (d - 1) + b / 2 * Real.log (d - 1) ^ 2) +
        b / 2 * (1 / (d - 1)) ^ 2 := by
  have hd0 : 0 < d := by linarith
  have hd1 : 0 < d - 1 := by linarith
  have hlogq : Real.log (d / (d - 1)) = Real.log d - Real.log (d - 1) := Real.log_div hd0.ne' hd1.ne'
  have hℓ1 : 1 / d ≤ Real.log d - Real.log (d - 1) := by
    have := Real.one_sub_inv_le_log_of_pos (show 0 < d / (d - 1) by positivity)
    rw [hlogq] at this
    have e : 1 - (d / (d - 1))⁻¹ = 1 / d := by field_simp; ring
    linarith
  have hℓ2 : Real.log d - Real.log (d - 1) ≤ 1 / (d - 1) := by
    have := Real.log_le_sub_one_of_pos (show 0 < d / (d - 1) by positivity)
    rw [hlogq] at this
    have e : d / (d - 1) - 1 = 1 / (d - 1) := by field_simp; ring
    linarith
  set ℓ := Real.log d - Real.log (d - 1) with hℓ
  have hL : 0 ≤ Real.log d := Real.log_nonneg (by linarith)
  have hℓ0 : 0 ≤ ℓ := le_trans (by positivity) hℓ1
  have hsq : ℓ ^ 2 ≤ (1 / (d - 1)) ^ 2 := pow_le_pow_left₀ hℓ0 hℓ2 2
  have hl1 : Real.log (d - 1) = Real.log d - ℓ := by rw [hℓ]; ring
  rw [hl1]
  have e1 : (a + b * Real.log d) / d = a * (1 / d) + b * Real.log d * (1 / d) := by field_simp
  rw [e1]
  have i1 := mul_le_mul_of_nonneg_left hℓ1 ha
  have i2 := mul_le_mul_of_nonneg_left hℓ1 (mul_nonneg hb hL)
  have i3 := mul_le_mul_of_nonneg_left hsq (by positivity : (0:ℝ) ≤ b / 2)
  nlinarith

/-- `Σ_{d ≤ n} (a + b log d)/d ≤ a(1 + log n) + (b/2) log² n + b`. -/
theorem sum_log_div_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (n : ℕ) :
    ∑ m ∈ Finset.range n, (a + b * Real.log ((m : ℝ) + 1)) / ((m : ℝ) + 1) ≤
      a * (1 + Real.log n) + b / 2 * Real.log n ^ 2 + b := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp; positivity
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  set F : ℕ → ℝ := fun m => a * Real.log ((m : ℝ) + 1) + b / 2 * Real.log ((m : ℝ) + 1) ^ 2 with hF
  rw [Finset.sum_range_succ']
  have h0 : (a + b * Real.log (((0 : ℕ) : ℝ) + 1)) / (((0 : ℕ) : ℝ) + 1) = a := by simp
  rw [h0]
  have hst : ∀ m ∈ Finset.range k, (a + b * Real.log (((m + 1 : ℕ) : ℝ) + 1)) / (((m + 1 : ℕ) : ℝ) + 1) ≤
      (F (m + 1) - F m) + b / 2 * (1 / ((m : ℝ) + 1) ^ 2) := by
    intro m _
    have hd : (2 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) + 1 := by
      push_cast; linarith [(Nat.cast_nonneg m : (0:ℝ) ≤ m)]
    have h := log_div_step ha hb hd
    have e1 : ((m + 1 : ℕ) : ℝ) + 1 - 1 = (m : ℝ) + 1 := by push_cast; ring
    rw [e1, one_div_pow] at h
    simp only [hF]
    calc _ ≤ _ := h
      _ = _ := by ring
  have hsum := Finset.sum_le_sum hst
  rw [Finset.sum_add_distrib, Finset.sum_range_sub (f := F), ← Finset.mul_sum] at hsum
  have hsq := sum_inv_sq_le_two k
  have hF0 : F 0 = 0 := by simp [hF]
  have hFk : F k = a * Real.log ((k + 1 : ℕ) : ℝ) + b / 2 * Real.log ((k + 1 : ℕ) : ℝ) ^ 2 := by
    simp only [hF]; push_cast; ring
  rw [hF0, hFk] at hsum
  have := mul_le_mul_of_nonneg_left hsq (by positivity : (0:ℝ) ≤ b / 2)
  nlinarith

end ChenSections.UpperErrorTernary
