import ChenSections.SharedWindows
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic

namespace UnifiedSievePilot

open Finset MeasureTheory Real Filter
open ChenSections.SharedWindows ChenSections.SquarefreeCharacters ChenSections.PrimitiveCharacters
open scoped Classical

noncomputable section

set_option maxHeartbeats 2000000 in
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

set_option maxHeartbeats 2000000 in
private theorem meanSquare_projector {n v u : ℕ} (family : Finset (DirichletCharacter ℂ n))
    (hu : Squarefree u)
    (hv : Odd v) (hou : Odd u) (hvu : v.Coprime u) {s : Finset ℕ}
    (w : ℕ → ℂ) {H B : ℝ}
    (hbase : ∀ m : ℕ, Odd m → offDiagonal s ∅ m (fun a => ‖w a‖) ≤ B / m)
    (hinner : ∀ a ∈ s, ∀ b ∈ s, familyInner family a b =
      (if (v:ℤ) ∣ (b:ℤ)-a then 1 else 0) * ∏ p ∈ u.primeFactors,
        ((if (p:ℤ) ∣ (b:ℤ)-a then 1 else 0) - 1/((p:ℂ)-1)))
    (hmass : ∑ a ∈ s, ‖w a‖^2 ≤ H) :
    (∑ χ ∈ family, ‖∑ a ∈ s, w a * χ (a : ZMod n)‖^2) / (n.totient : ℝ)
      ≤ H * density u + B * correction u / v := by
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
    _ ≤ _ := by linarith only [hDiag, hoff, show B / v * correction u = B * correction u / v by ring]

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

private theorem offDiagonal_empty_mono {first second : Finset ℕ} (subset : first ⊆ second)
    (m : ℕ) (lower upper : ℕ → ℝ) (lowerNonneg : ∀ p, 0 ≤ lower p)
    (upperNonneg : ∀ p, 0 ≤ upper p) (weightBound : ∀ p ∈ first, lower p ≤ upper p) :
    offDiagonal first ∅ m lower ≤ offDiagonal second ∅ m upper := by
  unfold offDiagonal
  simp only [Finset.prod_empty, mul_one]
  calc
    _ ≤ ∑ p ∈ first, ∑ q ∈ first,
      if onCongruence m p q then upper p * upper q else 0 := by
      apply Finset.sum_le_sum
      intro p pMember
      apply Finset.sum_le_sum
      intro q qMember
      split_ifs
      · exact mul_le_mul (weightBound p pMember) (weightBound q qMember)
          (lowerNonneg q) (upperNonneg p)
      · exact le_rfl
    _ ≤ _ := by
      apply (Finset.sum_le_sum fun p _ => Finset.sum_le_sum_of_subset_of_nonneg subset
        (fun q _ _ => by split_ifs; exacts [mul_nonneg (upperNonneg p) (upperNonneg q), le_rfl])).trans
      exact Finset.sum_le_sum_of_subset_of_nonneg subset (fun p _ _ =>
        Finset.sum_nonneg fun q _ => by split_ifs; exacts [mul_nonneg (upperNonneg p) (upperNonneg q), le_rfl])

/-- The primitive mean square with a sharp off-diagonal pair charge.
This form retains true short-prime spacing in place of the uniform width. -/
theorem pilotPoissonPrimitiveShortMeanSquare {f : ℕ} (squarefree : Squarefree f) (odd : Odd f)
    (points : Finset ℕ) (coefficients : ℕ → ℂ) {harmonicCap pairCap : ℝ}
    (support : ∀ p ∈ points, 0 < p)
    (weightBound : ∀ p ∈ points, ‖coefficients p‖ ≤ 1 / sqrt (p : ℝ))
    (harmonic : (∑ p ∈ points, 1 / (p : ℝ)) ≤ harmonicCap)
    (spacing : ∀ m : ℕ, Odd m →
      offDiagonal points ∅ m (fun p => 1 / sqrt (p : ℝ)) ≤ pairCap / m) :
    (∑ χ ∈ primitiveFamily f, ‖∑ p ∈ points, coefficients p * χ (p : ZMod f)‖ ^ 2) /
      (f.totient : ℝ) ≤ harmonicCap * ChenSections.SharedWindows.density f + pairCap * correction f := by
  classical
  let units := points.filter (fun p : ℕ => p.Coprime f)
  have subset : units ⊆ points := Finset.filter_subset _ _
  simp_rw [remove_nonunits _ points coefficients]
  have bound (m : ℕ) (modulusOdd : Odd m) :
      offDiagonal units ∅ m (fun p => ‖coefficients p‖) ≤ pairCap / m := by
    refine (offDiagonal_empty_mono subset m _ _ (fun p => norm_nonneg _) (fun p => by positivity)
      (fun p member => weightBound p (subset member))).trans (spacing m modulusOdd)
  have mass : (∑ p ∈ units, ‖coefficients p‖ ^ 2) ≤ harmonicCap := by
    apply (Finset.sum_le_sum (g := fun p : ℕ => 1 / (p : ℝ)) ?_).trans
    · exact (Finset.sum_le_sum_of_subset_of_nonneg subset (fun _ _ _ => by positivity)).trans harmonic
    · intro p member
      have positive : 0 < (p : ℝ) := Nat.cast_pos.mpr (support p (subset member))
      calc
        _ ≤ (1 / sqrt (p : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (weightBound p (subset member)) 2
        _ = _ := by rw [div_pow, one_pow, Real.sq_sqrt positive.le]
  have projection := meanSquare_projector (primitiveFamily f) squarefree (v := 1) (by decide) odd
    (by simp) coefficients bound
    (fun p pMem q qMem => by
      have h := squarefreePrimitiveProjector squarefree p q
        (Nat.isCoprime_iff_coprime.mpr (Finset.mem_filter.mp pMem).2)
        (Nat.isCoprime_iff_coprime.mpr (Finset.mem_filter.mp qMem).2)
      simpa only [Nat.cast_one, one_dvd, ite_true, one_mul, familyInner, primitiveInner] using h)
    mass
  simpa using projection

/-- The short column is the exact finite Mellin sum on its supplied prime band. -/
def pilotPoissonShortColumn {f : ℕ} (χ : DirichletCharacter ℂ f)
    (points : Finset ℕ) (amplitude : ℕ → ℝ) (height : ℝ) : ℂ :=
  ∑ p ∈ points, ((amplitude p : ℂ) * (p : ℂ) ^ (-((1 / 2 : ℂ) + (height : ℂ) * Complex.I))) * χ (p : ZMod f)

/-- Integrate the uniform character mean-square estimate against the positive
two-width density. Each individual weighted square is integrable. -/
theorem pilotPoissonShortMoment_le {f : ℕ} [NeZero f] (squarefree : Squarefree f) (odd : Odd f)
    (points : Finset ℕ) (amplitude : ℕ → ℝ) {harmonicCap pairCap : ℝ}
    (amplitudeBound : ∀ p ∈ points, |amplitude p| ≤ 1)
    (support : ∀ p ∈ points, 0 < p)
    (harmonic : (∑ p ∈ points, 1 / (p : ℝ)) ≤ harmonicCap)
    (spacing : ∀ m : ℕ, Odd m →
      offDiagonal points ∅ m (fun p => 1 / sqrt (p : ℝ)) ≤ pairCap / m)
    {kernel : ℝ → ℝ} (kernelMeasurable : Measurable kernel)
    (kernelNonneg : ∀ y, 0 ≤ kernel y) (kernelIntegrable : Integrable kernel) :
    (∀ χ ∈ primitiveFamily f,
      Integrable (fun y => kernel y * ‖pilotPoissonShortColumn χ points amplitude y‖ ^ 2)) ∧
      (∑ χ ∈ primitiveFamily f, (∫ y : ℝ, kernel y * ‖pilotPoissonShortColumn χ points amplitude y‖ ^ 2)) /
        (f.totient : ℝ) ≤ (∫ y : ℝ, kernel y) *
          (harmonicCap * ChenSections.SharedWindows.density f + pairCap * correction f) := by
  classical
  let bound := harmonicCap * ChenSections.SharedWindows.density f + pairCap * correction f
  have modulusPos : (0 : ℝ) < f.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos f))
  have pointwise (y : ℝ) :
      (∑ χ ∈ primitiveFamily f, ‖pilotPoissonShortColumn χ points amplitude y‖ ^ 2) / (f.totient : ℝ) ≤ bound := by
    unfold pilotPoissonShortColumn
    refine pilotPoissonPrimitiveShortMeanSquare squarefree odd points _ support ?_ harmonic spacing
    intro p member
    have positive : 0 < (p : ℝ) := Nat.cast_pos.mpr (support p member)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, ← Complex.ofReal_natCast,
      Complex.norm_cpow_eq_rpow_re_of_pos positive,
      Complex.neg_re]
    have re : ((1 / 2 : ℂ) + (y : ℂ) * Complex.I).re = 1 / 2 := by simp [Complex.mul_re]
    rw [re, Real.rpow_neg positive.le, ← Real.sqrt_eq_rpow, one_div]
    exact mul_le_of_le_one_left (by positivity) (amplitudeBound p member)
  have each (χ : DirichletCharacter ℂ f) (member : χ ∈ primitiveFamily f) :
      Integrable (fun y => kernel y * ‖pilotPoissonShortColumn χ points amplitude y‖ ^ 2) := by
    have measurable : Measurable (fun y => kernel y * ‖pilotPoissonShortColumn χ points amplitude y‖ ^ 2) := by
      unfold pilotPoissonShortColumn
      fun_prop
    refine (kernelIntegrable.mul_const (bound * (f.totient : ℝ))).mono'
      measurable.aestronglyMeasurable (Eventually.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (kernelNonneg y) (sq_nonneg _))]
    refine mul_le_mul_of_nonneg_left ?_ (kernelNonneg y)
    exact (Finset.single_le_sum (f := fun other : DirichletCharacter ℂ f =>
      ‖pilotPoissonShortColumn other points amplitude y‖ ^ 2) (fun _ _ => sq_nonneg _) member).trans
      ((div_le_iff₀ modulusPos).mp (pointwise y))
  refine ⟨each, ?_⟩
  have pointwiseWeighted (y : ℝ) :
      (∑ χ ∈ primitiveFamily f, kernel y * ‖pilotPoissonShortColumn χ points amplitude y‖ ^ 2) /
        (f.totient : ℝ) ≤ kernel y * bound := by
    rw [← Finset.mul_sum, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (pointwise y) (kernelNonneg y)
  rw [← integral_finsetSum _ each, ← integral_div, ← integral_mul_const]
  exact integral_mono ((integrable_finsetSum _ each).div_const _) (kernelIntegrable.mul_const _)
    pointwiseWeighted

#print axioms pilotPoissonPrimitiveShortMeanSquare
#print axioms pilotPoissonShortMoment_le

end

end UnifiedSievePilot
