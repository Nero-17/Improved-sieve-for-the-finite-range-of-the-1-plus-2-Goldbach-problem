import ChenSections.LowerSwitchedProofShort
import ChenSections.LowerSwitchedProofFourierShape
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.DirichletCharacter.Bounds

namespace ChenSections.LongWindowsPower

open ArithmeticFunction hiding log
open Real Finset LowerSwitchedProof LowerSwitchedProofMellin
  LowerSwitchedProofFactorization LowerSwitchedProofShort
noncomputable section

def mangoldtColumn {f : ℕ} (N : ℕ) (χ : DirichletCharacter ℂ f) (left v : ℝ) : ℂ :=
  ∑ n ∈ range N, ((vonMangoldt n/log n:ℝ):ℂ)*
    ((longWindow left (log n):ℂ)*χ (n:ZMod f))*(n:ℂ)^(-critical v)

def charge (left : ℝ) (n : ℕ) : ℝ :=
  if n.Prime then 0 else vonMangoldt n/log n * longWindow left (log n)/sqrt n

theorem log_nat_nonneg (n : ℕ) : 0 ≤ log n := by
  rcases n.eq_zero_or_pos with rfl|hn
  · simp
  · exact log_nonneg (by exact_mod_cast hn : 1 ≤ (n:ℝ))

theorem window_bound (left u : ℝ) : 0 ≤ longWindow left u ∧ longWindow left u ≤ 1 :=
  ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩

theorem charge_nonneg (left : ℝ) (n : ℕ) : 0 ≤ charge left n := by
  unfold charge; split_ifs
  · exact le_rfl
  · exact div_nonneg (mul_nonneg (div_nonneg vonMangoldt_nonneg (log_nat_nonneg _)) (window_bound _ _).1)
      (sqrt_nonneg _)

theorem mangoldt_to_charge {f : ℕ} (N : ℕ) (χ : DirichletCharacter ℂ f) (left v : ℝ) :
    ‖mangoldtColumn N χ left v - longColumn N χ left v‖ ≤ ∑ n ∈ range N, charge left n := by
  classical
  unfold mangoldtColumn longColumn column longPrimes
  rw [sum_filter,←sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum; intro n hn
  by_cases hp : n.Prime
  · have hl := log_pos (by exact_mod_cast hp.one_lt : 1<(n:ℝ))
    simp [charge,hp,vonMangoldt_apply_prime hp,div_self hl.ne']
  · simp only [charge,ite_eq_right hp,sub_zero]
    rcases n.eq_zero_or_pos with rfl|hn
    · simp
    have h₀ : 0<(n:ℝ) := by exact_mod_cast hn
    have hc : ‖(n:ℂ)^(-critical v)‖ = 1/Real.sqrt (n:ℝ) := by
      rw [←Complex.ofReal_natCast,Complex.norm_cpow_eq_rpow_re_of_pos h₀,Complex.neg_re,
        critical_re,Real.rpow_neg h₀.le,Real.sqrt_eq_rpow]
      simp only [one_div]
    have hr := div_nonneg (vonMangoldt_nonneg (n:=n)) (log_nat_nonneg n)
    have hw := (window_bound left (log n)).1
    simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr,abs_of_nonneg hw,hc]
    calc
      _ ≤ (vonMangoldt n/log n)*(longWindow left (log n)*1)*(1/sqrt n) := by
        gcongr
        exact DirichletCharacter.norm_le_one χ _
      _ = _ := by ring

theorem charge_support {left : ℝ} {n : ℕ} (hn : charge left n ≠ 0) :
    ∃ p k : ℕ, p.Prime ∧ 2≤k ∧ p^k=n ∧
      15.0875 < log n ∧ log n < LowerSwitchedProofLongNumerics.plateauEnd left+1 := by
  have hnp : ¬n.Prime := fun h => hn (by simp [charge,h])
  have hΛ : vonMangoldt n ≠ 0 := fun h => hn (by simp [charge,hnp,h])
  have hW : longWindow left (log n) ≠ 0 := fun h => hn (by simp [charge,hnp,h])
  obtain ⟨p,k,hp,hk,hpow⟩ := (isPrimePow_nat_iff n).mp (vonMangoldt_ne_zero_iff.mp hΛ)
  have hk2 : 2 ≤ k := by
    by_contra! h
    have hk1 : k=1 := by omega
    exact hnp (hpow ▸ (by simpa only [hk1,pow_one] using hp))
  exact ⟨p,k,hp,hk2,hpow,lt_of_not_ge (fun h => hW (LowerSwitchedProofFourierShape.below h)),
    lt_of_not_ge (fun h => hW (LowerSwitchedProofFourierShape.above h))⟩

theorem charge_primePower_le {p k : ℕ} (hp : p.Prime) (hk : 0 < k) (left : ℝ) :
    charge left (p^k) ≤ (1/(k:ℝ))*longWindow left (log (p^k:ℕ))/sqrt (p^k:ℕ) := by
  unfold charge
  have hk0 : 0 < (k:ℝ) := by exact_mod_cast hk
  split_ifs
  · exact div_nonneg (mul_nonneg (by positivity) (window_bound _ _).1) (sqrt_nonneg _)
  · rw [vonMangoldt_apply_pow hk.ne',vonMangoldt_apply_prime hp]
    have hlog := log_pos (by exact_mod_cast hp.one_lt : 1<(p:ℝ))
    have hratio : log p/log (p^k:ℕ) = 1/(k:ℝ) := by
      rw [Nat.cast_pow,log_pow]
      field_simp [hlog.ne',hk0.ne']
    rw [hratio]

end
end ChenSections.LongWindowsPower
