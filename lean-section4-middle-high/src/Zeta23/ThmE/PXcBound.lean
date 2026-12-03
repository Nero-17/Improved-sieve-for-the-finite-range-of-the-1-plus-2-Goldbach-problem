/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import Zeta23.PrimeSideA.Basic
import Zeta23.PrimeSideA.Ends
import Zeta23.ThmE.Hypotheses

open MeasureTheory Real Set Finset
open scoped BigOperators ArithmeticFunction

noncomputable section

namespace Zeta23
namespace ThmE

open Zeta23.PrimeSide

variable (κ q : ℕ) (c : ℕ → ℂ)

/-- `|P_{X,c}(τ)| ≤ √X` for `X` large (mirror of `PX_abs_le`; only `‖c‖ ≤ 1` is used). -/
lemma PXc_abs_le (hcheb : ChebyshevMertens) (hc : CoeffOK q c) :
    ∃ x₀ : ℝ, 1 ≤ x₀ ∧ ∀ X : ℝ, x₀ ≤ X → ∀ τ : ℝ, |PXc c X τ| ≤ Real.sqrt X := by
  obtain ⟨x₀, hx₀⟩ := hcheb.cheb1b
  refine ⟨max x₀ 1, le_max_right _ _, fun X hX τ => ?_⟩
  have hXx : x₀ ≤ X := (le_max_left _ _).trans hX
  have hX1 : (1:ℝ) ≤ X := (le_max_right _ _).trans hX
  have hπ3 : (3:ℝ) < π := Real.pi_gt_three
  unfold PXc
  rw [abs_mul, abs_neg, abs_of_pos (by positivity : (0:ℝ) < 1 / π)]
  have hsum : |(∑ n ∈ Finset.Ioc 0 ⌊X⌋₊,
      ((Λ n : ℝ) : ℂ) * c n * (n : ℂ) ^ (-(1 / 2 : ℂ) - Complex.I * τ)).re|
      ≤ ∑ n ∈ Finset.Ioc 0 ⌊X⌋₊, Λ n / Real.sqrt n := by
    refine (Complex.abs_re_le_norm _).trans ?_
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn => ?_)
    have hn0 : 0 < n := (Finset.mem_Ioc.1 hn).1
    rw [norm_mul, norm_mul]
    have h1 : ‖((Λ n : ℝ) : ℂ)‖ = Λ n := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    have h2 : ‖(n : ℂ) ^ (-(1 / 2 : ℂ) - Complex.I * τ)‖ = 1 / Real.sqrt n := by
      rw [Complex.norm_natCast_cpow_of_pos hn0]
      have hre : (-(1 / 2 : ℂ) - Complex.I * τ).re = -(1/2 : ℝ) := by simp
      rw [hre, Real.rpow_neg (Nat.cast_nonneg n), ← Real.sqrt_eq_rpow, one_div]
    rw [h1, h2]
    calc Λ n * ‖c n‖ * (1 / Real.sqrt n) ≤ Λ n * 1 * (1 / Real.sqrt n) := by
          gcongr
          exact hc.norm_le n
      _ = Λ n / Real.sqrt n := by ring
  calc 1 / π * |(∑ n ∈ Finset.Ioc 0 ⌊X⌋₊,
        ((Λ n : ℝ) : ℂ) * c n * (n : ℂ) ^ (-(1 / 2 : ℂ) - Complex.I * τ)).re|
      ≤ 1 / π * ∑ n ∈ Finset.Ioc 0 ⌊X⌋₊, Λ n / Real.sqrt n := by
        apply mul_le_mul_of_nonneg_left hsum (by positivity)
    _ ≤ 1 / π * (3 * Real.sqrt X) := by
        apply mul_le_mul_of_nonneg_left (hx₀ X hXx) (by positivity)
    _ ≤ Real.sqrt X := by
        rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
        nlinarith [Real.sqrt_nonneg X]

#print axioms PXc_abs_le

end ThmE
end Zeta23
