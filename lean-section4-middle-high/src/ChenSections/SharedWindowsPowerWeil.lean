import ChenSections.SharedWindowsPowerColumn
import ChenSections.DirichletWindowFormulaPrime
import ChenSections.LowerSwitchedProofFourierTest

namespace ChenSections.LongWindowsPower
open Finset LowerSwitchedProof LowerSwitchedProofMellin LowerSwitchedProofFourier
  LowerSwitchedProofFourierShape LowerSwitchedProofFourierTest LowerSwitchedProofLongNumerics
  DirichletWindowFormula
noncomputable section

theorem negative_test_zero (left v : ℝ) (n : ℕ) : test left v (-Real.log n) = 0 := by
  have h : -(Real.log n) ≤ 15.0875 := by linarith [log_nat_nonneg n]
  simp [test,LowerSwitchedProofFourierShape.weight,below h]

private theorem critical_phase {n : ℕ} (hn : n≠0) (v : ℝ) :
    (n:ℂ)^(-critical v) = (Real.sqrt n : ℂ)⁻¹ * phase (-v) (Real.log n) := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hl : Complex.log (n:ℂ) = (Real.log n:ℂ) := by
    rw [←Complex.ofReal_natCast,←Complex.ofReal_log hp.le]
  have hh : (Real.sqrt n:ℂ)⁻¹ = Complex.exp (-(1/2:ℂ)*(Real.log n:ℂ)) := by
    rw [Real.sqrt_eq_rpow,Real.rpow_def_of_pos hp,Complex.ofReal_exp,←Complex.exp_neg]
    push_cast
    ring_nf
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hn),hl,hh,phase,←Complex.exp_add,critical]
  congr 1
  push_cast
  ring

theorem weil_prime_term {q : ℕ} (χ : DirichletCharacter ℂ q) (left v : ℝ) (n : ℕ) :
    primeTerm (fun m => χ (m:ZMod q)) (test left v) n =
      ((ArithmeticFunction.vonMangoldt n/Real.log n:ℝ):ℂ)*
      ((longWindow left (Real.log n):ℂ)*χ (n:ZMod q))*(n:ℂ)^(-critical v) := by
  rw [primeTerm,negative_test_zero]
  rcases eq_or_ne n 0 with rfl|hn
  · simp
  rw [critical_phase hn,test,LowerSwitchedProofFourierShape.weight]
  push_cast
  ring

theorem weil_prime_eq_mangoldt {q N : ℕ} (χ : DirichletCharacter ℂ q) (left v : ℝ)
    (hN : 0<N) (hcut : plateauEnd left+1≤Real.log N) :
    ∑' n : ℕ, primeTerm (fun m => χ (m:ZMod q)) (test left v) n =
      mangoldtColumn N χ left v := by
  calc
    _ = ∑n∈range N, primeTerm (fun m => χ (m:ZMod q)) (test left v) n := by
      apply tsum_eq_sum
      intro n hn
      have h : N ≤ n := Nat.le_of_not_gt (mem_range.not.mp hn)
      have hl := hcut.trans (Real.log_le_log (by exact_mod_cast hN) (by exact_mod_cast h : (N:ℝ)≤n))
      rw [weil_prime_term,above hl]
      simp
    _ = _ := sum_congr rfl (fun n _ => weil_prime_term χ left v n)

theorem weil_prime_windows {q N : ℕ} (χ : DirichletCharacter ℂ q) (v : ℝ)
    (hN : 0<N) (hL : 40.625≤Real.log N) :
    (∑' n : ℕ, primeTerm (fun m => χ (m:ZMod q)) (test (65/16) v) n) =
      mangoldtColumn N χ (65/16) v ∧
    (∑' n : ℕ, primeTerm (fun m => χ (m:ZMod q)) (test 9 v) n) =
      mangoldtColumn N χ 9 v :=
  ⟨weil_prime_eq_mangoldt _ _ _ hN ((by norm_num [plateauEnd] : plateauEnd (65/16)+1≤40.625).trans hL),
   weil_prime_eq_mangoldt _ _ _ hN ((by norm_num [plateauEnd] : plateauEnd 9+1≤40.625).trans hL)⟩

end
end ChenSections.LongWindowsPower
