import ChenSections.SharedWindowsSpacing
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Algebra.BigOperators.Field

namespace ChenSections.SharedWindows

open Finset
noncomputable section

def localFactor (p a b : ℕ) : ℝ :=
  (if (p : ℤ) ∣ (b : ℤ) - a then (p : ℝ) - 2 else 1) / ((p : ℝ) - 1)

def density (u : ℕ) : ℝ := ∏ p ∈ u.primeFactors, ((p : ℝ)-2) / ((p : ℝ)-1)

def correction (u : ℕ) : ℝ := (∏ p ∈ u.primeFactors, (2 - 3/(p:ℝ))) / u.totient

def offDiagonal (window primes : Finset ℕ) (m : ℕ) (w : ℕ → ℝ) : ℝ :=
  ∑ a ∈ window, ∑ b ∈ window, if onCongruence m a b then
    (w a * w b) * ∏ p ∈ primes, localFactor p a b else 0

private theorem onCongruence_mul {p m a b : ℕ} (hc : m.Coprime p) :
    onCongruence (m*p) a b ↔ onCongruence m a b ∧ (p : ℤ) ∣ (b : ℤ) - a := by
  unfold onCongruence
  rw [Nat.cast_mul]
  constructor
  · rintro ⟨hab, hd⟩
    exact ⟨⟨hab, dvd_trans (dvd_mul_right _ _) hd⟩, dvd_trans (dvd_mul_left _ _) hd⟩
  · rintro ⟨⟨hab, h₁⟩, h₂⟩
    exact ⟨hab, (Nat.isCoprime_iff_coprime.mpr hc).mul_dvd h₁ h₂⟩

private theorem offDiagonal_insert {window primes : Finset ℕ} {p m : ℕ} (w : ℕ → ℝ)
    (hp : p ∉ primes) (hc : m.Coprime p) :
    offDiagonal window (insert p primes) m w =
      (offDiagonal window primes m w + ((p:ℝ)-3)*offDiagonal window primes (m*p) w) /
        ((p:ℝ)-1) := by
  classical
  unfold offDiagonal
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro b hb
  rw [Finset.prod_insert hp]
  simp only [onCongruence_mul hc, localFactor]
  by_cases h : onCongruence m a b <;> by_cases hd : (p:ℤ) ∣ (b:ℤ)-a <;>
    simp [h, hd] <;> ring

/-- Expansion over the squarefree prime factors. Each new prime contributes
the original modulus and its multiple by p, where spacing gains a factor p. -/
theorem offDiagonal_le_product {window : Finset ℕ} (w : ℕ → ℝ) {B : ℝ}
    (hbase : ∀ m : ℕ, Odd m → offDiagonal window ∅ m w ≤ B/m)
    (primes : Finset ℕ) (m : ℕ) (hm : Odd m)
    (hp : ∀ p ∈ primes, p.Prime ∧ Odd p) (hc : ∀ p ∈ primes, m.Coprime p) :
    offDiagonal window primes m w ≤
      B / m * ∏ p ∈ primes, (2 - 3/(p:ℝ)) / ((p:ℝ)-1) := by
  classical
  induction primes using Finset.induction_on generalizing m with
  | empty => simpa using hbase m hm
  | @insert p s hps ih =>
    have hprime := (hp p (mem_insert_self _ _)).1
    have hodd := (hp p (mem_insert_self _ _)).2
    have hpn : 3 ≤ p := by
      obtain ⟨k,hk⟩ := hodd
      have := hprime.two_le
      omega
    have hp' : ∀ q ∈ s, q.Prime ∧ Odd q := fun q h => hp q (mem_insert_of_mem h)
    have hc' : ∀ q ∈ s, m.Coprime q := fun q h => hc q (mem_insert_of_mem h)
    have hcp := hc p (mem_insert_self _ _)
    have h₁ := ih m hm hp' hc'
    have h₂ := ih (m*p) (hm.mul hodd) hp' (fun q hq =>
      Nat.coprime_mul_iff_left.mpr ⟨hc' q hq,
        (Nat.coprime_primes hprime (hp' q hq).1).mpr fun he => hps (he ▸ hq)⟩)
    have hpos : (3:ℝ) ≤ p := by exact_mod_cast hpn
    have hp0 : (p:ℝ) ≠ 0 := by linarith
    have hp1 : (p:ℝ)-1 ≠ 0 := by linarith
    have hm0 : (m:ℝ) ≠ 0 := by
      obtain ⟨k,hk⟩ := hm
      exact_mod_cast (by omega : m ≠ 0)
    rw [offDiagonal_insert w hps hcp, Finset.prod_insert hps]
    apply (div_le_iff₀ (by linarith : 0 < (p:ℝ)-1)).mpr
    refine (add_le_add h₁ (mul_le_mul_of_nonneg_left h₂ (by linarith))).trans_eq ?_
    push_cast
    field_simp [hp1]
    ring

private theorem totient_prime_product (s : Finset ℕ) (hp : ∀ p ∈ s, p.Prime) :
    ((∏ p ∈ s, p).totient : ℝ) = ∏ p ∈ s, ((p:ℝ)-1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hps ih =>
    have hprime := hp p (mem_insert_self _ _)
    have hprime' : ∀ q ∈ s, q.Prime := fun q hq => hp q (mem_insert_of_mem hq)
    have hc : p.Coprime (∏ q ∈ s, q) := Nat.coprime_prod_right_iff.mpr fun q hq =>
      (Nat.coprime_primes hprime (hprime' q hq)).mpr fun he => hps (he ▸ hq)
    rw [Finset.prod_insert hps, Finset.prod_insert hps, Nat.totient_mul hc,
      Nat.cast_mul, ih hprime', Nat.totient_prime hprime, Nat.cast_sub hprime.one_le, Nat.cast_one]

theorem correction_product {u : ℕ} (hu : Squarefree u) :
    correction u = ∏ p ∈ u.primeFactors, (2-3/(p:ℝ))/((p:ℝ)-1) := by
  have h := totient_prime_product u.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp)
  rw [Nat.prod_primeFactors_of_squarefree hu] at h
  rw [correction, h, Finset.prod_div_distrib]

end
end ChenSections.SharedWindows
