import ChenSections.LowerRowProofEulerCharacters
import ChenSections.LowerRowProofEulerTail
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.Analysis.Calculus.LogDeriv

/-! The logarithmic derivative of the primitive L-functions in the ordinary outer family. -/

namespace ChenSections.LowerRowProof

open DirichletCharacter ChenSections.SquarefreeCharacters
open scoped BigOperators Classical ArithmeticFunction LSeries.notation
noncomputable section

local instance {m : ℕ} [NeZero m] (χ : DirichletCharacter ℂ m) :
    NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩

/-- Absolute convergence and the Euler identity for the continued Dirichlet L-function. -/
theorem twisted_mangoldt_hasSum {m : ℕ} [NeZero m] (χ : DirichletCharacter ℂ m)
    {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun n : ℕ => χ (n : ZMod m) * (ArithmeticFunction.vonMangoldt n : ℂ) / (n : ℂ)^s)
      (-logDeriv χ.LFunction s) := by
  have hs0 : s ≠ 0 := by intro heq; norm_num [heq] at hs
  have h := (χ.LSeriesSummable_twist_vonMangoldt hs : Summable _).hasSum
  have heq := χ.LSeries_twist_vonMangoldt_eq hs
  rw [← χ.deriv_LFunction_eq_deriv_LSeries hs, ← χ.LFunction_eq_LSeries hs, neg_div,
    ← logDeriv_apply] at heq
  rw [← heq]
  exact h.congr_fun (fun n => by rw [LSeries.term_of_ne_zero' hs0]; rfl)

private theorem character_sum_norm {v u n : ℕ} [NeZero v] [NeZero u]
    (χ : DirichletCharacter ℂ u) :
    ‖∑ ξ : DirichletCharacter ℂ v,
      (glue v u (ξ,χ)).primitiveCharacter (n : ZMod (glue v u (ξ,χ)).conductor)‖ ≤
      (v.totient : ℝ) := by
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ξ : DirichletCharacter ℂ v, (1 : ℝ) :=
      Finset.sum_le_sum fun ξ _ => (glue v u (ξ,χ)).primitiveCharacter.norm_le_one _
    _ = _ := by simp [← Nat.card_eq_fintype_card, card_eq_totient_of_hasEnoughRootsOfUnity]

/-- The norm controls either sign of the real part in the Hadamard identity. -/
theorem outer_primitive_logDeriv_norm {q j u : ℕ} [NeZero q] [NeZero u]
    (hq : q.Prime) (hq59 : 59 ≤ q) (hj : 0 < j) (hc : (q^j).Coprime u)
    (χ : DirichletCharacter ℂ u) (hχ : χ.IsPrimitive) :
    ‖∑ ξ : DirichletCharacter ℂ (q^j),
      logDeriv (glue (q^j) u (ξ,χ)).primitiveCharacter.LFunction (2.43 : ℂ)‖ ≤
      ((q^j).totient : ℝ) * 0.0046 := by
  let f (n : ℕ) := (∑ ξ : DirichletCharacter ℂ (q^j),
    (glue (q^j) u (ξ,χ)).primitiveCharacter (n : ZMod (glue (q^j) u (ξ,χ)).conductor)) *
    (ArithmeticFunction.vonMangoldt n : ℂ) / (n : ℂ)^(2.43 : ℂ)
  have hs : 1 < (2.43 : ℂ).re := by norm_num
  have hsum : HasSum f (∑ ξ : DirichletCharacter ℂ (q^j),
      -logDeriv (glue (q^j) u (ξ,χ)).primitiveCharacter.LFunction (2.43 : ℂ)) := by
    simpa only [f, ← Finset.sum_div, ← Finset.sum_mul] using
      (hasSum_sum (s := Finset.univ) (fun (ξ : DirichletCharacter ℂ (q^j)) _ =>
        twisted_mangoldt_hasSum (glue (q^j) u (ξ,χ)).primitiveCharacter hs))
  rw [Finset.sum_neg_distrib] at hsum
  rw [← norm_neg, ← hsum.tsum_eq]
  apply sparse_euler_tsum_bound hq59 (Nat.cast_nonneg _)
  · intro n hn
    interval_cases n <;> simp [f]
  · intro n hn hnq hn1
    have hcop : n.Coprime (q^j) := (hq.coprime_iff_not_dvd.mpr hnq).symm.pow_right _
    have hne : (n : ZMod (q^j)) ≠ 1 := by
      intro h
      have hmod : 1 ≡ n [MOD q^j] := (ZMod.natCast_eq_natCast_iff ..).mp (by simpa using h.symm)
      exact hn1 ((dvd_pow_self q (by omega : j ≠ 0)).trans
        ((Nat.modEq_iff_dvd' (by omega : 1 ≤ n)).mp hmod))
    simp [f, sum_primitive_glue_of_coprime hc hcop χ hχ, hne]
  · intro n hn
    have hn' : 0 < n := by omega
    have hnΛ := ArithmeticFunction.vonMangoldt_nonneg (n := n)
    have hden : 0 ≤ (n : ℝ) ^ (2.43 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
    unfold f
    rw [norm_div, norm_mul, Complex.norm_natCast_cpow_of_pos hn', Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg hnΛ]
    have hexp : (2.43 : ℂ).re = (2.43 : ℝ) := by norm_num
    rw [hexp, mul_div_assoc]
    exact (mul_le_mul_of_nonneg_right (character_sum_norm (n := n) χ)
      (div_nonneg hnΛ hden)).trans (mul_le_mul_of_nonneg_left (quadratic_mangoldt_decay hn')
        (Nat.cast_nonneg _))

/-- The Euler contribution averaged over all outer characters, including the principal one. -/
theorem outer_primitive_logDeriv_real_average {q j u : ℕ} [NeZero q] [NeZero u]
    (hq : q.Prime) (hq59 : 59 ≤ q) (hj : 0 < j) (hc : (q^j).Coprime u)
    (χ : DirichletCharacter ℂ u) (hχ : χ.IsPrimitive) :
    (∑ ξ : DirichletCharacter ℂ (q^j),
      (logDeriv (glue (q^j) u (ξ,χ)).primitiveCharacter.LFunction (2.43 : ℂ)).re) /
        (q^j).totient ≤ 0.0046 := by
  have hφ : 0 < ((q^j).totient : ℝ) :=
    Nat.cast_pos.mpr (Nat.totient_pos.mpr (pow_pos hq.pos _))
  apply (div_le_iff₀ hφ).2
  rw [← Complex.re_sum, mul_comm (0.0046 : ℝ)]
  exact (Complex.re_le_norm _).trans (outer_primitive_logDeriv_norm hq hq59 hj hc χ hχ)

end
end ChenSections.LowerRowProof
