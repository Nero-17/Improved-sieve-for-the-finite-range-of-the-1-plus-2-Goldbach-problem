import ChenSections.SharedWindowsApplied

namespace ChenSections.SharedWindows

open Finset Real ChenSections.PrimitiveCharacters ChenSections.SquarefreeCharacters
open scoped Classical
noncomputable section

theorem density_nonneg (u : ℕ) : 0 ≤ density u := by
  apply Finset.prod_nonneg
  intro p h
  have h₀ : (2:ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors h).two_le
  exact div_nonneg (by linarith) (by linarith)

/-- Exact fraction of primitive characters among the complete character group. -/
theorem primitive_card_density {u : ℕ} (hu : Squarefree u) :
    ((primitiveFamily u).card : ℝ) / u.totient = density u := by
  apply Complex.ofReal_injective
  calc
    _ = primitiveInner u 1 1 := by simp [primitiveInner, nsmul_eq_mul]
    _ = _ := by
      have hc : IsCoprime (1:ℤ) (u:ℤ) := ⟨1, 0, by ring⟩
      rw [squarefreePrimitiveProjector hu 1 1 hc hc]
      simp only [sub_self, dvd_zero, ite_true, density, Complex.ofReal_prod, Complex.ofReal_div,
        Complex.ofReal_sub, Complex.ofReal_natCast, Complex.ofReal_ofNat, Complex.ofReal_one]
      apply Finset.prod_congr rfl
      intro p h
      have hne : (p:ℂ)-1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (Nat.prime_of_mem_primeFactors h).ne_one)
      field_simp
      <;> ring

private theorem first_moment {u : ℕ} (hu : Squarefree u) (value : DirichletCharacter ℂ u → ℝ)
    {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h : (∑ χ ∈ primitiveFamily u, (value χ)^2) / u.totient ≤
      c^2 * density u + d^2 * correction u) :
    (∑ χ ∈ primitiveFamily u, value χ) / u.totient ≤
      density u * c + Real.sqrt (density u * correction u) * d := by
  have hφ : (0:ℝ) < u.totient := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero hu.ne_zero)
  have hD := density_nonneg u
  have hC := correction_nonneg (u := u)
  have hs := Finset.sum_mul_sq_le_sq_mul_sq (primitiveFamily u) (fun _ => (1:ℝ)) value
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hs
  have hnorm : ((∑ χ ∈ primitiveFamily u, value χ)/(u.totient:ℝ))^2 ≤
      (((primitiveFamily u).card:ℝ)/u.totient) *
        ((∑ χ ∈ primitiveFamily u, (value χ)^2)/(u.totient:ℝ)) := by
    rw [div_pow, div_mul_div_comm, ← pow_two]
    exact (div_le_div_iff_of_pos_right (sq_pos_of_pos hφ)).mpr hs
  rw [primitive_card_density hu] at hnorm
  have hh := hnorm.trans (mul_le_mul_of_nonneg_left h hD)
  have hprod : 0 ≤ density u * correction u := mul_nonneg hD hC
  have hcross : 0 ≤ (density u * c) * (Real.sqrt (density u * correction u) * d) := by positivity
  have hsquare := congrArg (fun x : ℝ => x*d^2) (Real.sq_sqrt hprod)
  apply le_of_sq_le_sq _ (by positivity)
  nlinarith only [hh, hcross, hsquare]

/-- The averaged |Qχ| bound needed in the first half of the switching argument. -/
theorem primitive_first_average {u : ℕ} (hu : Squarefree u) (hou : Odd u)
    {s : Finset ℕ} (w : ℕ → ℂ) (hp : ∀ n ∈ s, n.Prime ∧ 4.0625 ≤ log n ∧ log n ≤ 9)
    (hw : ∀ n ∈ s, ‖w n‖ ≤ 1/√(n:ℝ)) :
    (∑ χ ∈ primitiveFamily u, ‖∑ n ∈ s, w n * χ (n : ZMod u)‖) / (u.totient : ℝ)
      ≤ density u * 0.94 + Real.sqrt (density u * correction u) * 60 := by
  apply first_moment hu _ (by norm_num) (by norm_num)
  exact (primitive_first_window hu hou w hp hw).trans (add_le_add
    (mul_le_mul_of_nonneg_right (by norm_num) (density_nonneg _))
    (mul_le_mul_of_nonneg_right (by norm_num) correction_nonneg))

/-- The averaged |Qχ| bound needed in the second half of the switching argument. -/
theorem primitive_second_average {u : ℕ} (hu : Squarefree u) (hou : Odd u)
    {s : Finset ℕ} (w : ℕ → ℂ) (hp : ∀ n ∈ s, n.Prime ∧ 9 ≤ log n ∧ log n ≤ 12.625)
    (hw : ∀ n ∈ s, ‖w n‖ ≤ 1/√(n:ℝ)) :
    (∑ χ ∈ primitiveFamily u, ‖∑ n ∈ s, w n * χ (n : ZMod u)‖) / (u.totient : ℝ)
      ≤ density u * 0.60 + Real.sqrt (density u * correction u) * 229 := by
  apply first_moment hu _ (by norm_num) (by norm_num)
  exact (primitive_second_window hu hou w hp hw).trans (add_le_add
    (mul_le_mul_of_nonneg_right (by norm_num) (density_nonneg _))
    (mul_le_mul_of_nonneg_right (by norm_num) correction_nonneg))

end
end ChenSections.SharedWindows
