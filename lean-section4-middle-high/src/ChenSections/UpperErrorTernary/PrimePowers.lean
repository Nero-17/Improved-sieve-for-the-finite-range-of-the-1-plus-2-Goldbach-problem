/- Extracted from calr3/ternary-goldbach, revision
330a61c74684d9da2950697ff068a9965592f3ac, under Apache-2.0.
The source declarations are unchanged. See UpperErrorTernary/LICENSE and NOTICE. -/
import Mathlib
open Finset
open scoped ArithmeticFunction.vonMangoldt
namespace ChenSections.UpperErrorTernary
/-- `∑_{a < n ≤ b} 1/(n(n−1)) ≤ 1/a − 1/b`. -/
theorem sum_inv_mul_pred_le {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ∑ n ∈ Ioc a b, (1 : ℝ) / (n * (n - 1)) ≤ 1 / a - 1 / b := by
  induction b with
  | zero => omega
  | succ b ih =>
    rcases Nat.lt_or_ge a (b + 1) with h | h
    · have hab' : a ≤ b := by omega
      rw [sum_Ioc_succ_top hab']
      have := ih hab'
      have hb : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
      have e : (1 : ℝ) / (((b : ℝ) + 1) * ((b : ℝ) + 1 - 1)) = 1 / b - 1 / (b + 1) := by
        rw [show (b : ℝ) + 1 - 1 = b by ring]; field_simp; ring
      push_cast; rw [e]; linarith
    · have : a = b + 1 := by omega
      subst this; simp

/-- The tail of `−log(1 − 1/p)` beyond the prime powers `≤ x`. -/
theorem neg_log_le (p K : ℕ) (hp : 2 ≤ p) :
    -Real.log (1 - 1 / (p : ℝ)) ≤ ∑ i ∈ range K, (1 / (p : ℝ)) ^ (i + 1) / (i + 1) +
      (1 / (p : ℝ)) ^ (K + 1) / (1 - 1 / p) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have hy : |1 / (p : ℝ)| < 1 := by
    rw [abs_of_pos (by positivity), div_lt_one hp0]; exact_mod_cast (by omega : 1 < p)
  have h := Real.abs_log_sub_add_sum_range_le hy K
  rw [abs_of_pos (by positivity : (0 : ℝ) < 1 / p)] at h
  have := (abs_le.1 h).1
  linarith

/-- `log ∏_{p ≤ x} p/(p−1) ≤ ∑_{d ≤ x} Λ(d)/(d log d) + 3/⌊√x⌋`. -/
theorem logF_le (x : ℕ) (hx : 4 ≤ x) :
    ∑ p ∈ (Icc 1 x).filter Nat.Prime, Real.log ((p : ℝ) / (p - 1)) ≤
      ∑ d ∈ Ioc 0 x, (Λ d : ℝ) / (d * Real.log d) + 3 / Nat.sqrt x := by
  set P := (Icc 1 x).filter Nat.Prime with hP
  set s := Nat.sqrt x with hs
  have hs1 : 2 ≤ s := by rw [hs, Nat.le_sqrt]; omega
  have hss : s * s ≤ x := Nat.sqrt_le x
  have hss' : x < (s + 1) * (s + 1) := Nat.lt_succ_sqrt x
  have hx0 : (0 : ℝ) < x := by exact_mod_cast (by omega : 0 < x)
  have hs0 : (0 : ℝ) < s := by exact_mod_cast (by omega : 0 < s)
  set K : ℕ → ℕ := fun p => Nat.log p x with hK
  -- pointwise
  have hpt : ∀ p ∈ P, Real.log ((p : ℝ) / (p - 1)) ≤
      ∑ i ∈ range (K p), (1 / (p : ℝ)) ^ (i + 1) / (i + 1) +
        (1 / (p : ℝ)) ^ (K p + 1) / (1 - 1 / p) := by
    intro p hp
    have hp2 := (mem_filter.1 hp).2.two_le
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
    have e : Real.log ((p : ℝ) / (p - 1)) = -Real.log (1 - 1 / (p : ℝ)) := by
      rw [← Real.log_inv]; congr 1; field_simp
    rw [e]; exact neg_log_le p (K p) hp2
  refine (sum_le_sum hpt).trans ?_
  rw [sum_add_distrib]
  -- main part: reindex by prime powers
  have hmain : ∑ p ∈ P, ∑ i ∈ range (K p), (1 / (p : ℝ)) ^ (i + 1) / (i + 1) ≤
      ∑ d ∈ Ioc 0 x, (Λ d : ℝ) / (d * Real.log d) := by
    rw [sum_sigma']
    set S := P.sigma (fun p => range (K p)) with hS
    set f : ℕ → ℝ := fun d => (Λ d : ℝ) / (d * Real.log d) with hf
    set g : (Σ _ : ℕ, ℕ) → ℕ := fun σ => σ.1 ^ (σ.2 + 1) with hg
    have hinj : ∀ a ∈ S, ∀ b ∈ S, g a = g b → a = b := by
      rintro ⟨p, i⟩ h1 ⟨q, j⟩ h2 he
      have hp := (mem_filter.1 (mem_sigma.1 h1).1).2
      have hq := (mem_filter.1 (mem_sigma.1 h2).1).2
      obtain ⟨rfl, rfl⟩ := Nat.Prime.pow_inj hp hq he
      rfl
    have hval : ∀ σ ∈ S, (1 / (σ.1 : ℝ)) ^ (σ.2 + 1) / (σ.2 + 1) = f (g σ) := by
      rintro ⟨p, i⟩ hσ
      have hp := (mem_filter.1 (mem_sigma.1 hσ).1).2
      have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
      have hlp : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp.one_lt)
      simp only [hf, hg]
      rw [ArithmeticFunction.vonMangoldt_apply_pow (by omega),
        ArithmeticFunction.vonMangoldt_apply_prime hp]
      push_cast
      rw [Real.log_pow, one_div_pow]
      push_cast
      field_simp
    rw [sum_congr rfl hval, ← sum_image hinj]
    apply sum_le_sum_of_subset_of_nonneg
    · intro d hd
      obtain ⟨⟨p, i⟩, hσ, rfl⟩ := mem_image.1 hd
      have hp := (mem_filter.1 (mem_sigma.1 hσ).1).2
      have hi := mem_range.1 (mem_sigma.1 hσ).2
      rw [mem_Ioc]
      refine ⟨pow_pos hp.pos _, ?_⟩
      calc p ^ (i + 1) ≤ p ^ (K p) := Nat.pow_le_pow_right hp.pos hi
        _ ≤ x := Nat.pow_log_le_self p (by omega)
    · intro d _ _
      have : 0 ≤ Real.log d := Real.log_natCast_nonneg d
      have : (0 : ℝ) ≤ Λ d := ArithmeticFunction.vonMangoldt_nonneg
      simp only [hf]
      positivity
  -- tail
  have htail : ∑ p ∈ P, (1 / (p : ℝ)) ^ (K p + 1) / (1 - 1 / p) ≤ 3 / s := by
    have hT : ∀ p ∈ P, (1 / (p : ℝ)) ^ (K p + 1) / (1 - 1 / p) ≤
        (if p ≤ s then (2 : ℝ) / x else 1 / ((p : ℝ) * (p - 1))) := by
      intro p hp
      have hpp := (mem_filter.1 hp).2
      have hp2 := hpp.two_le
      have hp0 : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
      have hp1 : (1 : ℝ) < p := by exact_mod_cast (by omega : 1 < p)
      have e : (1 / (p : ℝ)) ^ (K p + 1) / (1 - 1 / p) =
          1 / (p : ℝ) ^ (K p + 1) * (p / (p - 1)) := by
        rw [one_div_pow]
        have : (p : ℝ) - 1 ≠ 0 := by linarith
        field_simp
      rw [e]
      split_ifs with h
      · -- `p^{K+1} > x`
        have hlt : x < p ^ (K p + 1) := Nat.lt_pow_succ_log_self hpp.one_lt x
        have hlt' : (x : ℝ) < (p : ℝ) ^ (K p + 1) := by exact_mod_cast hlt
        have h2 : (p : ℝ) / (p - 1) ≤ 2 := by
          rw [div_le_iff₀ (by linarith)]; have : (2 : ℝ) ≤ p := by exact_mod_cast hp2
          linarith
        calc 1 / (p : ℝ) ^ (K p + 1) * (p / (p - 1)) ≤ 1 / x * 2 :=
              mul_le_mul (div_le_div_of_nonneg_left (by norm_num) hx0 hlt'.le) h2
                (by positivity) (by positivity)
          _ = 2 / x := by ring
      · have hK1 : 1 ≤ K p := by
          rw [hK]; exact Nat.le_log_of_pow_le hpp.one_lt (by
            have := (mem_Icc.1 (mem_filter.1 hp).1).2; simpa using this)
        have hpow : (p : ℝ) ^ 2 ≤ (p : ℝ) ^ (K p + 1) := pow_le_pow_right₀ hp1.le (by omega)
        calc 1 / (p : ℝ) ^ (K p + 1) * (p / (p - 1)) ≤ 1 / (p : ℝ) ^ 2 * (p / (p - 1)) :=
              mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by norm_num) (by positivity) hpow)
                (by have : (0 : ℝ) < p - 1 := by linarith
                    positivity)
          _ = 1 / (p * (p - 1)) := by
              have : (p : ℝ) - 1 ≠ 0 := by linarith
              field_simp
    refine (sum_le_sum hT).trans ?_
    rw [sum_ite]
    have hA : ∑ p ∈ P.filter (fun p => p ≤ s), (2 : ℝ) / x ≤ s * (2 / x) := by
      rw [sum_const, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have : (P.filter (fun p => p ≤ s)).card ≤ (Icc 1 s).card := by
        apply card_le_card
        intro p hp
        have h1 := mem_filter.1 hp
        have h2 := mem_filter.1 h1.1
        exact mem_Icc.2 ⟨(mem_Icc.1 h2.1).1, h1.2⟩
      rw [Nat.card_Icc] at this
      exact_mod_cast (by omega : (P.filter (fun p => p ≤ s)).card ≤ s)
    have hB : ∑ p ∈ P.filter (fun p => ¬ p ≤ s), (1 : ℝ) / (p * (p - 1)) ≤ 1 / s - 1 / x := by
      refine le_trans ?_ (sum_inv_mul_pred_le (a := s) (b := x) (by omega) (by nlinarith))
      apply sum_le_sum_of_subset_of_nonneg
      · intro p hp
        have h1 := mem_filter.1 hp
        have h2 := mem_filter.1 h1.1
        exact mem_Ioc.2 ⟨by omega, (mem_Icc.1 h2.1).2⟩
      · intro n hn _
        have : (1 : ℝ) ≤ n := by exact_mod_cast (by have := (mem_Ioc.1 hn).1; omega)
        have : (0 : ℝ) ≤ n - 1 := by linarith
        positivity
    have hsx : (s : ℝ) * (2 / x) ≤ 2 / s := by
      have : ((s * s : ℕ) : ℝ) ≤ x := by exact_mod_cast hss
      push_cast at this
      rw [mul_div_assoc', div_le_div_iff₀ hx0 hs0]; nlinarith
    have : (0 : ℝ) ≤ 1 / x := by positivity
    have e3 : (3 : ℝ) / s = 2 / s + 1 / s := by ring
    linarith
  linarith


/-- `∑_{m ≤ n} Λ(m) f(m) = ∑_{p ≤ n} ∑_{k ≤ log_p n} log p · f(p^k)` (as in Mathlib's
`Chebyshev.psi_eq_sum_mul_log_prime`, with a weight). -/
theorem sum_vonMangoldt_mul_eq (n : ℕ) (f : ℕ → ℝ) :
    ∑ m ∈ Icc 1 n, (ArithmeticFunction.vonMangoldt m : ℝ) * f m =
      ∑ p ∈ Nat.primesLE n, ∑ k ∈ Icc 1 (p.log n), Real.log p * f (p ^ k) := calc
  _ = ∑ m ∈ ((Icc 1 n).filter Nat.Prime).biUnion fun p ↦ image (p ^ ·) (Icc 1 (p.log n)),
        (ArithmeticFunction.vonMangoldt m : ℝ) * f m := by
    refine (sum_subset (fun q hq ↦ ?_) fun x hx ↦ ?_).symm
    · simp only [mem_biUnion, mem_filter, mem_Icc, mem_image] at hq ⊢
      obtain ⟨p, _, k, ⟨_, hk⟩, rfl⟩ := hq
      exact ⟨by grind, Nat.pow_le_of_le_log (by linarith) hk⟩
    · intro hnot
      refine mul_eq_zero_of_left ?_ _
      simp only [mem_biUnion, mem_filter, mem_Icc, mem_image, not_exists, not_and, and_imp] at hnot
      rw [ArithmeticFunction.vonMangoldt_eq_zero_iff, isPrimePow_nat_iff]
      rintro ⟨p, k, hp, hk, rfl⟩
      simp only [mem_Icc] at hx
      have hpn : p ≤ n := (Nat.le_of_dvd (by lia) (dvd_pow_self p hk.ne')).trans hx.2
      exact hnot p hp.one_le hpn hp k (by lia) (Nat.le_log_of_pow_le hp.one_lt hx.2) rfl
  _ = ∑ p ∈ Icc 1 n with p.Prime, ∑ q ∈ image (fun k ↦ p ^ k) (Icc 1 (p.log n)),
        (ArithmeticFunction.vonMangoldt q : ℝ) * f q := by
      rw [sum_biUnion <| by rw [pairwiseDisjoint_iff]; grind [Nat.Prime.pow_inj']]
  _ = ∑ p ∈ Nat.primesLE n, ∑ k ∈ Icc 1 (p.log n),
        (ArithmeticFunction.vonMangoldt (p ^ k) : ℝ) * f (p ^ k) := by
      refine sum_congr (Nat.primesLE_eq_filter_Icc_one n).symm fun p hp ↦ ?_
      exact sum_image fun a _ b _ hab ↦
        Nat.pow_right_injective (Nat.two_le_of_mem_primesLE hp) hab
  _ = _ := by
      refine sum_congr rfl fun p hp ↦ sum_congr rfl fun k hk ↦ ?_
      rw [ArithmeticFunction.vonMangoldt_apply_pow (by simp at hk; lia),
        ArithmeticFunction.vonMangoldt_apply_prime (Nat.prime_of_mem_primesLE hp)]
end ChenSections.UpperErrorTernary
