import ChenSections.SharedWindowsCoefficients
import ChenSections.SquarefreeCharacters

/-! Actual mixed-character squared norms of arbitrary bounded prime weights. -/
namespace ChenSections.SharedWindows

open Finset ChenSections.SquarefreeCharacters ChenSections.PrimitiveCharacters
open scoped Classical
noncomputable section

def mixedFamily (v u : ℕ) [NeZero v] := ((Finset.univ : Finset (DirichletCharacter ℂ v))
  ×ˢ primitiveFamily u).image (glue v u)

private theorem weighted_matrix {n : ℕ} (family : Finset (DirichletCharacter ℂ n))
    (s : Finset ℕ) (w : ℕ → ℂ) :
    (∑ χ ∈ family, ‖∑ a ∈ s, w a * χ (a : ZMod n)‖^2) / (n.totient : ℝ) =
      (∑ a ∈ s, ∑ b ∈ s, (star (w a) * w b) * familyInner family a b).re := by
  classical
  have hnorm (z : ℂ) : star z * z = ((‖z‖^2 : ℝ) : ℂ) := by
    rw [mul_comm, Complex.sq_norm]; exact Complex.mul_conj z
  have swap (f : ℕ → ℕ → DirichletCharacter ℂ n → ℂ) :
      (∑ χ ∈ family, ∑ a ∈ s, ∑ b ∈ s, f a b χ) =
      ∑ a ∈ s, ∑ b ∈ s, ∑ χ ∈ family, f a b χ := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  have he : (∑ χ ∈ family, star (∑ a ∈ s, w a * χ (a : ZMod n)) *
      (∑ a ∈ s, w a * χ (a : ZMod n))) / (n.totient : ℂ) =
      ∑ a ∈ s, ∑ b ∈ s, (star (w a) * w b) * familyInner family a b := by
    simp_rw [star_sum, Finset.sum_mul, Finset.mul_sum, star_mul]
    calc
      _ = (∑ χ ∈ family, ∑ a ∈ s, ∑ b ∈ s,
         (star (w a) * w b) * (star (χ (a : ZMod n)) * χ (b : ZMod n))) / (n.totient : ℂ) := by
        congr 1
        exact Finset.sum_congr rfl fun χ _ => Finset.sum_congr rfl fun a _ =>
          Finset.sum_congr rfl fun b _ => by ring
      _ = _ := by
        rw [swap, Finset.sum_div]
        apply Finset.sum_congr rfl
        intro a ha
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro b hb
        rw [← Finset.mul_sum, mul_div_assoc]
        simp [familyInner]
  simp_rw [hnorm] at he
  apply_fun Complex.re at he
  simpa only [← Complex.ofReal_sum, ← Complex.ofReal_natCast, ← Complex.ofReal_div,
    Complex.ofReal_re] using he

private theorem abs_projector_factor (p a b : ℕ) (hp : 3 ≤ p) :
    ‖((if (p:ℤ) ∣ (b:ℤ)-a then 1 else 0) - 1/((p:ℂ)-1) : ℂ)‖ = localFactor p a b := by
  have h : (3:ℝ) ≤ p := by exact_mod_cast hp
  have h' : 0 < (p:ℝ)-1 := by linarith
  have hc : (p:ℂ)-1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : p ≠ 1))
  unfold localFactor
  by_cases hd : (p:ℤ) ∣ (b:ℤ)-a
  · simp only [ite_eq_left hd]
    rw [show (1:ℂ)-1/((p:ℂ)-1) = (((p:ℝ)-2)/((p:ℝ)-1) : ℝ) by push_cast; field_simp; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (by linarith) h'.le)]
  · simp only [ite_eq_right hd, zero_sub, norm_neg, norm_div, norm_one]
    rw [show ((p:ℂ)-1) = (((p:ℝ)-1 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos h']

private theorem meanSquare_projector {n v u : ℕ} (family : Finset (DirichletCharacter ℂ n))
    (hu : Squarefree u)
    (hv : Odd v) (hou : Odd u) (hvu : v.Coprime u) {s : Finset ℕ}
    (w : ℕ → ℂ) {lower upper H : ℝ} (hwidth : lower ≤ upper)
    (hw : ∀ a ∈ s, Odd a ∧ lower ≤ (a : ℝ) ∧ (a : ℝ) ≤ upper)
    (hinner : ∀ a ∈ s, ∀ b ∈ s, familyInner family a b =
      (if (v:ℤ) ∣ (b:ℤ)-a then 1 else 0) * ∏ p ∈ u.primeFactors,
        ((if (p:ℤ) ∣ (b:ℤ)-a then 1 else 0) - 1/((p:ℂ)-1)))
    (hmass : ∑ a ∈ s, ‖w a‖^2 ≤ H) :
    (∑ χ ∈ family, ‖∑ a ∈ s, w a * χ (a : ZMod n)‖^2) / (n.totient : ℝ)
      ≤ H * density u + (H*(upper-lower)/2) * correction u / v := by
  classical
  have hp (p : ℕ) (h : p ∈ u.primeFactors) : p.Prime ∧ Odd p := by
    exact ⟨Nat.prime_of_mem_primeFactors h, hou.of_dvd_nat (Nat.dvd_of_mem_primeFactors h)⟩
  have hp3 (p : ℕ) (h : p ∈ u.primeFactors) : 3 ≤ p := by
    have ⟨hpr, ⟨k,hk⟩⟩ := hp p h
    have := hpr.two_le
    omega
  have hD : 0 ≤ density u := by
    apply Finset.prod_nonneg
    intro p h
    have hreal : (3:ℝ) ≤ p := by exact_mod_cast hp3 p h
    exact div_nonneg (by linarith) (by linarith)
  have hbase (m : ℕ) (hm : Odd m) : offDiagonal s ∅ m (fun a => ‖w a‖) ≤
      H*(upper-lower)/2/m := by
    simpa [offDiagonal] using ordered_spacing (fun a => ‖w a‖) hm hw hwidth hmass
  have hoff := offDiagonal_le_product (fun a => ‖w a‖) hbase u.primeFactors v hv hp
    (fun p h => hvu.coprime_dvd_right (Nat.dvd_of_mem_primeFactors h))
  rw [← correction_product hu] at hoff
  have hDiag := mul_le_mul_of_nonneg_right hmass hD
  rw [weighted_matrix]
  calc
    _ ≤ ∑ a ∈ s, ∑ b ∈ s, ‖(star (w a) * w b) * familyInner family a b‖ := by
      simp only [Complex.re_sum]; grw [Complex.re_le_norm]
    _ = (∑ a ∈ s, ‖w a‖^2) * density u + offDiagonal s u.primeFactors v (fun a => ‖w a‖) := by
      rw [Finset.sum_mul]
      unfold offDiagonal
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro a ha
      have diag : (∑ b ∈ s, if b = a then ‖w a‖^2 * density u else 0) =
          ‖w a‖^2 * density u := by simp [ha]
      rw [← diag, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro b hb
      have ht := hinner a ha b hb
      simp only [ht, norm_mul, norm_star, norm_prod]
      have hfac : (∏ p ∈ u.primeFactors, ‖((if (p : ℤ) ∣ (b:ℤ)-a then 1 else 0) -
          1/((p:ℂ)-1) : ℂ)‖) = ∏ p ∈ u.primeFactors, localFactor p a b :=
        Finset.prod_congr rfl fun p h => abs_projector_factor p a b (hp3 p h)
      rw [hfac]
      by_cases he : a = b
      · subst b; simp [onCongruence, localFactor, density, pow_two]
      · by_cases hd : (v:ℤ) ∣ (b:ℤ)-a <;> simp [onCongruence, he, Ne.symm he, hd, mul_assoc]
    _ ≤ _ := by linarith [show H * (upper-lower) / 2 / v * correction u =
      H*(upper-lower)/2 * correction u / v by ring]

private theorem remove_nonunits {n : ℕ} (χ : DirichletCharacter ℂ n) (s : Finset ℕ)
    (w : ℕ → ℂ) : (∑ a ∈ s, w a * χ (a : ZMod n)) =
      ∑ a ∈ s.filter (fun a : ℕ => a.Coprime n), w a * χ (a : ZMod n) := by
  classical
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro a ha h
  have hu : ¬IsUnit (a : ZMod n) := fun hh => h (Finset.mem_filter.mpr
    ⟨ha, (ZMod.isUnit_iff_coprime _ _).mp hh⟩)
  rw [χ.map_nonunit hu, mul_zero]

/-- No coprimality restriction on window entries. Nonunit character columns vanish.
The input permits all complex sharp weights, ramps, and subsets of the window. -/
theorem mixed_meanSquare {v u : ℕ} [NeZero v] (hu : Squarefree u)
    (hv : Odd v) (hou : Odd u) (hvu : v.Coprime u) {s : Finset ℕ}
    (w : ℕ → ℂ) {lower upper H : ℝ} (hwidth : lower ≤ upper)
    (hw : ∀ a ∈ s, Odd a ∧ lower ≤ (a : ℝ) ∧ (a : ℝ) ≤ upper)
    (hmass : ∑ a ∈ s, ‖w a‖^2 ≤ H) :
    (∑ χ ∈ mixedFamily v u, ‖∑ a ∈ s, w a * χ (a : ZMod (v*u))‖^2) / ((v*u).totient : ℝ)
      ≤ H * density u + (H*(upper-lower)/2) * correction u / v := by
  simp_rw [remove_nonunits _ s w]
  apply meanSquare_projector _ hu hv hou hvu _ hwidth (fun a ha => hw a (mem_filter.mp ha).1)
  · intro a ha b hb
    exact mixedSquarefreeProjector hu hvu _ _ (Nat.isCoprime_iff_coprime.mpr (mem_filter.mp ha).2)
      (Nat.isCoprime_iff_coprime.mpr (mem_filter.mp hb).2)
  · exact (Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun i _ _ => sq_nonneg _)).trans hmass

/-- Pure primitive-character version of the same bound, in the exact character
family at level u and with the manuscript's 1/φ(u) normalization. -/
theorem primitive_meanSquare {u : ℕ} (hu : Squarefree u) (hou : Odd u) {s : Finset ℕ}
    (w : ℕ → ℂ) {lower upper H : ℝ} (hwidth : lower ≤ upper)
    (hw : ∀ a ∈ s, Odd a ∧ lower ≤ (a : ℝ) ∧ (a : ℝ) ≤ upper)
    (hmass : ∑ a ∈ s, ‖w a‖^2 ≤ H) :
    (∑ χ ∈ primitiveFamily u, ‖∑ a ∈ s, w a * χ (a : ZMod u)‖^2) / (u.totient : ℝ)
      ≤ H * density u + (H*(upper-lower)/2) * correction u := by
  simp_rw [remove_nonunits _ s w]
  have he := meanSquare_projector (primitiveFamily u) hu (v := 1) (by decide) hou
    (by simp) w hwidth (s := s.filter fun a : ℕ => a.Coprime u)
    (fun a ha => hw a (mem_filter.mp ha).1)
    (fun a ha b hb => by
      have h := squarefreePrimitiveProjector hu a b
        (Nat.isCoprime_iff_coprime.mpr (mem_filter.mp ha).2)
        (Nat.isCoprime_iff_coprime.mpr (mem_filter.mp hb).2)
      simpa only [Nat.cast_one, one_dvd, ite_true, one_mul, familyInner, primitiveInner] using h)
    ((Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun i _ _ => sq_nonneg _)).trans hmass)
  simpa using he

/-- Dropping the principal character or restricting to any subfamily preserves
an upper bound with the original normalization. -/
theorem meanSquare_subfamily {n : ℕ} {small full : Finset (DirichletCharacter ℂ n)}
    (hs : small ⊆ full) (value : DirichletCharacter ℂ n → ℂ) {upper : ℝ}
    (h : (∑ χ ∈ full, ‖value χ‖^2)/(n.totient:ℝ) ≤ upper) :
    (∑ χ ∈ small, ‖value χ‖^2)/(n.totient:ℝ) ≤ upper :=
  (div_le_div_of_nonneg_right (Finset.sum_le_sum_of_subset_of_nonneg hs
    (fun χ _ _ => sq_nonneg _)) (Nat.cast_nonneg _)).trans h

end
end ChenSections.SharedWindows
