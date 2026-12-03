import ChenSections.Section4SpectralMangoldt

namespace ChenSections.Section4Spectrum.Window
open Real Finset LowerSwitchedProofMellin
open ArithmeticFunction hiding log
noncomputable section

def primeColumn (W : Window) {q : ℕ} (χ : DirichletCharacter ℂ q) (N : ℕ) (τ : ℝ) : ℂ :=
  ∑ p ∈ (range N).filter Nat.Prime, ((W.ramp (log p):ℂ)*χ (p:ZMod q))*(p:ℂ)^(-critical τ)

def powerCharge (W : Window) (n : ℕ) : ℝ :=
  if n.Prime then 0 else vonMangoldt n/log n * W.ramp (log n)/sqrt n

theorem powerCharge_nonneg (W : Window) (n : ℕ) : 0 ≤ W.powerCharge n := by
  unfold powerCharge
  split_ifs
  · exact le_rfl
  · exact div_nonneg (mul_nonneg (div_nonneg vonMangoldt_nonneg (LongWindowsPower.log_nat_nonneg _))
      (le_max_left _ _)) (sqrt_nonneg _)

theorem prime_difference (W : Window) {q : ℕ} (χ : DirichletCharacter ℂ q) (N : ℕ) (τ : ℝ) :
    ‖W.mangoldtColumn χ N τ - W.primeColumn χ N τ‖ ≤ ∑ n ∈ range N, W.powerCharge n := by
  classical
  unfold mangoldtColumn primeColumn
  rw [sum_filter,←sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro n hn
  by_cases hp : n.Prime
  · have hl := log_pos (by exact_mod_cast hp.one_lt : 1<(n:ℝ))
    simp [powerCharge,hp,vonMangoldt_apply_prime hp,div_self hl.ne']
  · simp only [powerCharge,ite_eq_right hp,sub_zero]
    rcases n.eq_zero_or_pos with rfl|hn
    · simp
    have h₀ : 0<(n:ℝ) := by exact_mod_cast hn
    have hc : ‖(n:ℂ)^(-critical τ)‖ = 1/Real.sqrt (n:ℝ) := by
      rw [←Complex.ofReal_natCast,Complex.norm_cpow_eq_rpow_re_of_pos h₀,Complex.neg_re,
        critical_re,Real.rpow_neg h₀.le,Real.sqrt_eq_rpow]
      simp only [one_div]
    have hr := div_nonneg (vonMangoldt_nonneg (n:=n)) (LongWindowsPower.log_nat_nonneg n)
    have hw : 0 ≤ W.ramp (log n) := le_max_left _ _
    simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr,abs_of_nonneg hw,hc]
    calc
      _ ≤ (vonMangoldt n/log n)*(W.ramp (log n)*1)*(1/sqrt n) := by
        gcongr
        exact DirichletCharacter.norm_le_one χ _
      _ = _ := by ring

theorem powerCharge_support (W : Window) {n : ℕ} (hn : W.powerCharge n ≠ 0) :
    ∃ p k : ℕ, p.Prime ∧ 2≤k ∧ p^k=n ∧ W.left<log n ∧ log n<W.right := by
  have hnp : ¬n.Prime := fun h => hn (by simp [powerCharge,h])
  have hΛ : vonMangoldt n ≠ 0 := fun h => hn (by simp [powerCharge,hnp,h])
  have hW : W.ramp (log n) ≠ 0 := fun h => hn (by simp [powerCharge,hnp,h])
  obtain ⟨p,k,hp,hk,hpow⟩ := (isPrimePow_nat_iff n).mp (vonMangoldt_ne_zero_iff.mp hΛ)
  have hk2 : 2 ≤ k := by
    by_contra! h
    have hk1 : k=1 := by omega
    exact hnp (hpow ▸ (by simpa only [hk1,pow_one] using hp))
  exact ⟨p,k,hp,hk2,hpow,lt_of_not_ge (fun h => hW (W.left_zero h)),
    lt_of_not_ge (fun h => hW (W.right_zero h))⟩

theorem powerCharge_le (W : Window) {p k : ℕ} (hp : p.Prime) (hk : 0<k) :
    W.powerCharge (p^k) ≤ (1/(k:ℝ))/sqrt (p^k:ℕ) := by
  unfold powerCharge
  split_ifs
  · positivity
  · rw [vonMangoldt_apply_pow hk.ne',vonMangoldt_apply_prime hp]
    have hlog := log_pos (by exact_mod_cast hp.one_lt : 1<(p:ℝ))
    have hratio : log p/log (p^k:ℕ) = 1/(k:ℝ) := by
      rw [Nat.cast_pow,log_pow]
      field_simp [hlog.ne',show (k:ℝ)≠0 by exact_mod_cast hk.ne']
    rw [hratio]
    apply div_le_div_of_nonneg_right _ (sqrt_nonneg _)
    exact mul_le_of_le_one_right (by positivity) (max_le zero_le_one (min_le_left _ _))

end
end ChenSections.Section4Spectrum.Window
