import ChenSections.SharedWindows
import ChenSections.SharedWindowsRanges

namespace ChenSections.SharedWindows

open Finset Real ChenSections.PrimitiveCharacters
open scoped Classical
noncomputable section

/-- Sharp weights have amplitude one. The same inequality applies to both
linear ramps and every real amplitude in the closed unit interval. -/
theorem mellin_weight_norm {n : ℕ} (hn : 0 < n) {z : ℂ} (hz : z.re = 1/2)
    {amplitude : ℝ} (ha : |amplitude| ≤ 1) :
    ‖(amplitude : ℂ) * (n : ℂ)^(-z)‖ ≤ 1 / √(n:ℝ) := by
  have hpos : (0:ℝ) < n := by exact_mod_cast hn
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have he : ‖(n:ℂ)^(-z)‖ = 1 / √(n:ℝ) := by
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hpos,
      Complex.neg_re, hz, Real.rpow_neg hpos.le, ← Real.sqrt_eq_rpow, one_div]
  rw [he]
  exact mul_le_of_le_one_left (by positivity) ha

private theorem square_mass {s : Finset ℕ} (w : ℕ → ℂ) {H : ℝ}
    (hp : ∀ n ∈ s, n.Prime) (hw : ∀ n ∈ s, ‖w n‖ ≤ 1/√(n:ℝ))
    (hH : ∑ n ∈ s, 1/(n:ℝ) ≤ H) : ∑ n ∈ s, ‖w n‖^2 ≤ H := by
  refine (Finset.sum_le_sum fun n hn => ?_).trans hH
  calc
    ‖w n‖^2 ≤ (1/√(n:ℝ))^2 := by gcongr; exact hw n hn
    _ = _ := by rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]

theorem correction_nonneg {u : ℕ} : 0 ≤ correction u := by
  apply div_nonneg _ (Nat.cast_nonneg _)
  apply Finset.prod_nonneg
  intro p hp
  have h := (Nat.prime_of_mem_primeFactors hp).two_le
  have h' : (2:ℝ) ≤ p := by exact_mod_cast h
  apply sub_nonneg.mpr
  exact (div_le_iff₀ (by linarith)).mpr (by linarith)

private theorem first_support {s : Finset ℕ} (hp : ∀ n ∈ s, n.Prime ∧ 4.0625 ≤ log n ∧ log n ≤ 9) :
    (∀ n ∈ s, Odd n ∧ (56:ℝ) ≤ n ∧ (n:ℝ) ≤ 8248) ∧ ∑ n ∈ s, 1/(n:ℝ) ≤ 0.782 := by
  have h (n : ℕ) (hn : n ∈ s) := first_window_support (hp n hn).1 (hp n hn).2
  refine ⟨fun n hn => ?_, first_integer_window fun n hn => ⟨(hp n hn).1, h n hn⟩⟩
  have ⟨hl,hu⟩ := h n hn
  exact ⟨(hp n hn).1.odd_of_ne_two (by omega), by exact_mod_cast hl, by exact_mod_cast hu.le⟩

private theorem second_support {s : Finset ℕ} (hp : ∀ n ∈ s, n.Prime ∧ 9 ≤ log n ∧ log n ≤ 12.625) :
    (∀ n ∈ s, Odd n ∧ (7936:ℝ) ≤ n ∧ (n:ℝ) ≤ 306944) ∧ ∑ n ∈ s, 1/(n:ℝ) ≤ 0.341 := by
  have h (n : ℕ) (hn : n ∈ s) := second_window_support (hp n hn).1 (hp n hn).2
  refine ⟨fun n hn => ?_, second_integer_window fun n hn => ⟨(hp n hn).1, h n hn⟩⟩
  have ⟨hl,hu⟩ := h n hn
  exact ⟨(hp n hn).1.odd_of_ne_two (by omega), by exact_mod_cast hl, by exact_mod_cast hu.le⟩

/-- Reciprocal mass of the entire sharp first-prime column. -/
theorem both_short_windows {s : Finset ℕ}
    (hs : ∀ n ∈ s, n.Prime ∧ 4.0625 ≤ log n ∧ log n ≤ 12.625) :
    ∑ n ∈ s, 1/(n:ℝ) ≤ 1.123 := by
  classical
  let lower : ℕ → Prop := fun n => log n ≤ 9
  have h₁ := (first_support (s := s.filter lower) (fun n hn =>
    ⟨(hs n (mem_filter.mp hn).1).1, (hs n (mem_filter.mp hn).1).2.1, (mem_filter.mp hn).2⟩)).2
  have h₂ := (second_support (s := s.filter fun n => ¬lower n) (fun n hn =>
    ⟨(hs n (mem_filter.mp hn).1).1, le_of_not_ge (mem_filter.mp hn).2,
      (hs n (mem_filter.mp hn).1).2.2⟩)).2
  have ht := sum_filter_add_sum_filter_not s lower (fun n : ℕ => 1/(n:ℝ))
  linarith

/-- Mixed mean square on the first short window, with certified numerical
coefficients. These retain the stronger finite-enumeration constants. -/
theorem mixed_first_window {v u : ℕ} [NeZero v] (hu : Squarefree u) (hv : Odd v)
    (hou : Odd u) (hc : v.Coprime u) {s : Finset ℕ} (w : ℕ → ℂ)
    (hp : ∀ n ∈ s, n.Prime ∧ 4.0625 ≤ log n ∧ log n ≤ 9)
    (hw : ∀ n ∈ s, ‖w n‖ ≤ 1/√(n:ℝ)) :
    (∑ χ ∈ mixedFamily v u, ‖∑ n ∈ s, w n * χ (n : ZMod (v*u))‖^2) / ((v*u).totient : ℝ)
      ≤ 0.782 * density u + 3203.072 * correction u / v := by
  have ⟨hw',hH⟩ := first_support hp
  convert mixed_meanSquare hu hv hou hc w (by norm_num) hw'
    (square_mass w (fun n hn => (hp n hn).1) hw hH) using 1 <;> norm_num

/-- Mixed mean square on the second short window. -/
theorem mixed_second_window {v u : ℕ} [NeZero v] (hu : Squarefree u) (hv : Odd v)
    (hou : Odd u) (hc : v.Coprime u) {s : Finset ℕ} (w : ℕ → ℂ)
    (hp : ∀ n ∈ s, n.Prime ∧ 9 ≤ log n ∧ log n ≤ 12.625)
    (hw : ∀ n ∈ s, ‖w n‖ ≤ 1/√(n:ℝ)) :
    (∑ χ ∈ mixedFamily v u, ‖∑ n ∈ s, w n * χ (n : ZMod (v*u))‖^2) / ((v*u).totient : ℝ)
      ≤ 0.341 * density u + 50980.864 * correction u / v := by
  have ⟨hw',hH⟩ := second_support hp
  convert mixed_meanSquare hu hv hou hc w (by norm_num) hw'
    (square_mass w (fun n hn => (hp n hn).1) hw hH) using 1 <;> norm_num

theorem primitive_first_window {u : ℕ} (hu : Squarefree u) (hou : Odd u)
    {s : Finset ℕ} (w : ℕ → ℂ) (hp : ∀ n ∈ s, n.Prime ∧ 4.0625 ≤ log n ∧ log n ≤ 9)
    (hw : ∀ n ∈ s, ‖w n‖ ≤ 1/√(n:ℝ)) :
    (∑ χ ∈ primitiveFamily u, ‖∑ n ∈ s, w n * χ (n : ZMod u)‖^2) / (u.totient : ℝ)
      ≤ 0.782 * density u + 3203.072 * correction u := by
  have ⟨hw',hH⟩ := first_support hp
  convert primitive_meanSquare hu hou w (by norm_num) hw'
    (square_mass w (fun n hn => (hp n hn).1) hw hH) using 1 <;> norm_num

theorem primitive_second_window {u : ℕ} (hu : Squarefree u) (hou : Odd u)
    {s : Finset ℕ} (w : ℕ → ℂ) (hp : ∀ n ∈ s, n.Prime ∧ 9 ≤ log n ∧ log n ≤ 12.625)
    (hw : ∀ n ∈ s, ‖w n‖ ≤ 1/√(n:ℝ)) :
    (∑ χ ∈ primitiveFamily u, ‖∑ n ∈ s, w n * χ (n : ZMod u)‖^2) / (u.totient : ℝ)
      ≤ 0.341 * density u + 50980.864 * correction u := by
  have ⟨hw',hH⟩ := second_support hp
  convert primitive_meanSquare hu hou w (by norm_num) hw'
    (square_mass w (fun n hn => (hp n hn).1) hw hH) using 1 <;> norm_num

end
end ChenSections.SharedWindows
