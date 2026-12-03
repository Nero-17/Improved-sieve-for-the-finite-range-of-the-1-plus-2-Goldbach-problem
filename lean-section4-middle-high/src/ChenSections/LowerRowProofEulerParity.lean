import ChenSections.LowerRowProofEuler
import ChenSections.LowerRowProofTrans
import ChenSections.UpperMassProofGamma

namespace ChenSections.LowerRowProof

open DirichletCharacter ChenSections.SquarefreeCharacters
open scoped BigOperators Classical
noncomputable section

local instance {m : ℕ} [NeZero m] (χ : DirichletCharacter ℂ m) :
    NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩

private theorem primitive_neg_one {m : ℕ} (χ : DirichletCharacter ℂ m) :
    χ.primitiveCharacter (-1) = χ (-1) := by
  calc
    _ = (changeLevel χ.conductor_dvd_level χ.primitiveCharacter) (-1) := by
      symm
      simpa using changeLevel_eq_cast_of_dvd' χ.primitiveCharacter χ.conductor_dvd_level
        (show IsCoprime (-1 : ℤ) (m : ℤ) from ⟨-1, 0, by ring⟩)
    _ = _ := by rw [changeLevel_primitiveCharacter]

/-- The mean of any function on the two parities is its ordinary two-point mean. -/
theorem outer_parity_sum {v u : ℕ} [NeZero v] [NeZero u] (hv : 2 < v)
    (χ : DirichletCharacter ℂ u) (a b : ℝ) :
    (∑ ξ : DirichletCharacter ℂ v,
        if (glue v u (ξ,χ)).primitiveCharacter.Even then a else b) =
      (v.totient : ℝ) * ((a+b)/2) := by
  have hzero : (∑ ξ : DirichletCharacter ℂ v,
      (glue v u (ξ,χ)).primitiveCharacter (-1)) = 0 := by
    have hne : (-1 : ZMod v) ≠ 1 := fun h => by
      rcases ZMod.neg_one_eq_one_iff.mp h with h|h <;> omega
    have he (ξ : DirichletCharacter ℂ v) : (glue v u (ξ,χ)) (-1) = ξ (-1)*χ (-1) := by
      simpa using glue_apply ξ χ (-1) ⟨-1, 0, by ring⟩
    simp only [primitive_neg_one, he, ← Finset.sum_mul, sum_characters_eq_zero ℂ hne, zero_mul]
  have ht : (∑ ξ : DirichletCharacter ℂ v,
      ((glue v u (ξ,χ)).primitiveCharacter (-1)).re) = 0 := by
    rw [← Complex.re_sum, hzero, Complex.zero_re]
  have hpoint {m : ℕ} (η : DirichletCharacter ℂ m) :
      (if η.Even then a else b) = (a+b)/2 + (η (-1)).re * ((a-b)/2) := by
    rcases η.even_or_odd with h|h
    · rw [ite_eq_left h, show η (-1) = 1 from h, Complex.one_re]; ring
    · rw [ite_eq_right h.not_even, show η (-1) = -1 from h, Complex.neg_re, Complex.one_re]; ring
  simp only [hpoint, Finset.sum_add_distrib, ← Finset.sum_mul, ht, zero_mul, add_zero,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card,
    card_eq_totient_of_hasEnoughRootsOfUnity]

private theorem log_upper (r b : ℚ) (h : ((Bound.logarithm r).valid &&
    decide ((Bound.logarithm r).hi ≤ b)) = true) : Real.log (r : ℝ) ≤ (b : ℝ) := by
  obtain ⟨hv,hb⟩ := Bool.and_eq_true_iff.mp h
  exact ((Bound.logarithm r).sound hv).2.trans (Rat.cast_le.mpr (of_decide_eq_true hb))

private theorem log_lower (r b : ℚ) (h : ((Bound.logarithm r).valid &&
    decide (b ≤ (Bound.logarithm r).lo)) = true) : (b : ℝ) ≤ Real.log (r : ℝ) := by
  obtain ⟨hv,hb⟩ := Bool.and_eq_true_iff.mp h
  exact (Rat.cast_le.mpr (of_decide_eq_true hb)).trans
    ((Bound.logarithm r).sound hv).1

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem arch_pair :
    (((Complex.digamma ((1.215 : ℝ) : ℂ)).re - Real.log Real.pi)/2 +
     ((Complex.digamma ((1.715 : ℝ) : ℂ)).re - Real.log Real.pi)/2)/2 ≤ -0.56457 := by
  have h₀ := log_upper 1.215 0.19475 (by decide +kernel)
  have h₁ := log_upper 1.715 0.53942 (by decide +kernel)
  have hp := log_lower 3.1415 1.14470 (by decide +kernel)
  norm_num at h₀ h₁ hp
  have hp' := hp.trans (Real.log_le_log (by norm_num) (by norm_num at *; linarith [Real.pi_gt_d4] : (6283/2000 : ℝ) ≤ Real.pi))
  have hd₀ := GammaEstimate.real_digamma_upper (show (0 : ℝ) < 1.215 by norm_num)
  have hd₁ := GammaEstimate.real_digamma_upper (show (0 : ℝ) < 1.715 by norm_num)
  norm_num at hd₀ hd₁ ⊢
  linarith

def outerArchimedeanTerm {m : ℕ} (η : DirichletCharacter ℂ m) : ℝ :=
  ((Complex.digamma (((2.43 + ((if η.Even then 0 else 1 : ℕ) : ℝ))/2 : ℝ) : ℂ)).re -
    Real.log Real.pi)/2

/-- The two archimedean contributions to the primitive outer family have their actual parities. -/
theorem outer_primitive_archimedean_average {v u : ℕ} [NeZero v] [NeZero u] (hv : 2 < v)
    (χ : DirichletCharacter ℂ u) :
    (∑ ξ : DirichletCharacter ℂ v, outerArchimedeanTerm (glue v u (ξ,χ)).primitiveCharacter)
      / v.totient ≤ -0.56457 := by
  let a := ((Complex.digamma ((1.215 : ℝ) : ℂ)).re - Real.log Real.pi)/2
  let b := ((Complex.digamma ((1.715 : ℝ) : ℂ)).re - Real.log Real.pi)/2
  have he {m : ℕ} (η : DirichletCharacter ℂ m) :
      outerArchimedeanTerm η = if η.Even then a else b := by
    by_cases h : η.Even <;> norm_num [outerArchimedeanTerm, a, b, h]
  simp only [he, outer_parity_sum hv χ a b]
  have hφ : (v.totient : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (by omega : 0 < v)).ne'
  rw [mul_div_cancel_left₀ _ hφ]
  exact arch_pair

/-- The entire non-conductor, non-pole constant in the averaged Hadamard identity of §2. -/
theorem outer_primitive_arch_euler_average {q j u : ℕ} [NeZero q] [NeZero u]
    (hq : q.Prime) (hq59 : 59 ≤ q) (hj : 0 < j) (hc : (q^j).Coprime u)
    (χ : DirichletCharacter ℂ u) (hχ : χ.IsPrimitive) :
    (∑ ξ : DirichletCharacter ℂ (q^j),
      (outerArchimedeanTerm (glue (q^j) u (ξ,χ)).primitiveCharacter +
      (logDeriv (glue (q^j) u (ξ,χ)).primitiveCharacter.LFunction (2.43 : ℂ)).re))
      / (q^j).totient / 1.93 ≤ -0.29 := by
  have hv : 2 < q^j := lt_of_lt_of_le (by omega : 2 < q)
    (Nat.le_of_dvd (pow_pos hq.pos _) (dvd_pow_self q (by omega : j ≠ 0)))
  rw [Finset.sum_add_distrib, add_div]
  exact (div_le_div_of_nonneg_right (add_le_add (outer_primitive_archimedean_average hv χ)
    (outer_primitive_logDeriv_real_average hq hq59 hj hc χ hχ)) (by norm_num : 0 ≤ (1.93 : ℝ))).trans
    (by norm_num)

end
end ChenSections.LowerRowProof
