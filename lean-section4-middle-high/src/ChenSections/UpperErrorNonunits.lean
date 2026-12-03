import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Cast.Order.Field
import Mathlib.Tactic

namespace ChenSections.UpperErrorNonunits

open scoped BigOperators Classical

/-- Nonunits in a column with no prime factor below z. -/
theorem nonunit_count (s : Finset ℕ) {d M : ℕ} (hd : d ≠ 0) {z : ℝ} (hz : 0 < z)
    (hs : s ⊆ Finset.Icc 1 M)
    (hrough : ∀ n ∈ s, ∀ p : ℕ, p.Prime → p ∣ n → z ≤ p) :
    (((s.filter fun n => ¬n.Coprime d).card : ℕ) : ℝ) ≤
      d.primeFactors.card * ((M:ℝ)/z) := by
  let divisors := d.primeFactors.filter (fun p : ℕ => z ≤ (p:ℝ))
  let multiples (p : ℕ) := (Finset.range (M+1)).filter (fun n => n ≠ 0 ∧ p ∣ n)
  have hsub : (s.filter fun n => ¬n.Coprime d) ⊆ divisors.biUnion multiples := by
    intro n hn
    obtain ⟨hn, hnc⟩ := Finset.mem_filter.mp hn
    obtain ⟨p,hp,hpn,hpd⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
    obtain ⟨hnpos,hnM⟩ := Finset.mem_Icc.mp (hs hn)
    exact Finset.mem_biUnion.mpr ⟨p,Finset.mem_filter.mpr
      ⟨Nat.mem_primeFactors.mpr ⟨hp,hpd,hd⟩,hrough n hn p hp hpn⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),by omega,hpn⟩⟩
  have hnat := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hreal : (((s.filter fun n => ¬n.Coprime d).card : ℕ) : ℝ)
      ≤ ∑ p ∈ divisors, ((multiples p).card:ℝ) := by exact_mod_cast hnat
  calc
    _ ≤ _ := hreal
    _ ≤ ∑ _p ∈ divisors, ((M:ℝ)/z) := by
      apply Finset.sum_le_sum
      intro p hp
      change ((Finset.filter _ (Finset.range M.succ)).card:ℝ) ≤ _
      rw [Nat.card_multiples']
      exact Nat.cast_div_le.trans (div_le_div_of_nonneg_left (by positivity) hz
        (Finset.mem_filter.mp hp).2)
    _ = (divisors.card:ℝ) * (M/z) := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (by exact_mod_cast (Finset.card_le_card (Finset.filter_subset _ _) : divisors.card ≤ d.primeFactors.card)) (by positivity)

/-- Change the principal-character center to the full product average. -/
theorem full_center_cost (s t : Finset ℕ) {d M K : ℕ} (hd : d ≠ 0) {z : ℝ} (hz : 0 < z)
    (hs : s ⊆ Finset.Icc 1 M) (ht : t ⊆ Finset.Icc 1 K)
    (hsrough : ∀ n ∈ s, ∀ p : ℕ, p.Prime → p ∣ n → z ≤ p)
    (htrough : ∀ n ∈ t, ∀ p : ℕ, p.Prime → p ∣ n → z ≤ p) :
    |(s.card:ℝ)*t.card/(d.totient:ℝ) -
      (s.filter (fun q => q.Coprime d)).card*(t.filter (fun n => n.Coprime d)).card/d.totient|
      ≤ 2 * M * K * d.primeFactors.card / (z*d.totient) := by
  have hsbad := nonunit_count s hd hz hs hsrough
  have htbad := nonunit_count t hd hz ht htrough
  have hsall := Finset.card_filter_add_card_filter_not (s := s) (fun q => q.Coprime d)
  have htall := Finset.card_filter_add_card_filter_not (s := t) (fun n => n.Coprime d)
  have hsC : (s.card:ℝ) ≤ M := by exact_mod_cast (Finset.card_le_card hs).trans_eq (by simp)
  have htC : (t.card:ℝ) ≤ K := by exact_mod_cast (Finset.card_le_card ht).trans_eq (by simp)
  have hsG : ((s.filter (fun q => q.Coprime d)).card:ℝ) ≤ s.card := by
    exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
  have htG : ((t.filter (fun n => n.Coprime d)).card:ℝ) ≤ t.card := by
    exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
  have h1 : (s.card:ℝ) - (s.filter (fun q => q.Coprime d)).card =
      (s.filter (fun q => ¬q.Coprime d)).card := by
    apply sub_eq_iff_eq_add.mpr
    rw [add_comm]
    exact_mod_cast hsall.symm
  have h2 : (t.card:ℝ) - (t.filter (fun n => n.Coprime d)).card =
      (t.filter (fun n => ¬n.Coprime d)).card := by
    apply sub_eq_iff_eq_add.mpr
    rw [add_comm]
    exact_mod_cast htall.symm
  have hdφ : (0:ℝ) < d.totient := by exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero hd)
  have hNN : (0:ℝ) ≤ (s.card:ℝ)*t.card -
      (s.filter (fun q => q.Coprime d)).card*(t.filter (fun n => n.Coprime d)).card :=
    sub_nonneg.mpr (mul_le_mul hsG htG (by positivity) (by positivity))
  rw [←sub_div, abs_of_nonneg (div_nonneg hNN hdφ.le), ←div_div, div_le_div_iff_of_pos_right hdφ]
  calc
    _ = ((s.card:ℝ) - (s.filter (fun q => q.Coprime d)).card) * t.card +
      (s.filter (fun q => q.Coprime d)).card * ((t.card:ℝ) - (t.filter (fun n => n.Coprime d)).card) := by ring
    _ ≤ d.primeFactors.card*((M:ℝ)/z)*K + M*(d.primeFactors.card*((K:ℝ)/z)) := by
      rw [h1,h2]
      exact add_le_add (mul_le_mul hsbad htC (by positivity) (by positivity))
        (mul_le_mul (hsG.trans hsC) htbad (by positivity) (by positivity))
    _ = _ := by ring

end ChenSections.UpperErrorNonunits
