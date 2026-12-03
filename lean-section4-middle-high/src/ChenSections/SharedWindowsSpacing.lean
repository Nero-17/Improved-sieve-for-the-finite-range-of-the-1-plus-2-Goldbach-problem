import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Spacing of odd integers and the ordered off-diagonal cost in a prime window. -/
namespace ChenSections.SharedWindows

open Finset
noncomputable section

private theorem separated_card {s : Finset ℕ} {lower upper gap : ℝ} (hl : lower ≤ upper)
    (hg : 0 ≤ gap) (hb : ∀ x ∈ s, lower ≤ (x : ℝ) ∧ (x : ℝ) ≤ upper)
    (hd : ∀ a ∈ s, ∀ b ∈ s, a < b → gap ≤ (b : ℝ) - a) :
    ((s.card : ℝ) - 1) * gap ≤ upper - lower := by
  induction s using Finset.induction_on_max generalizing upper with
  | empty => simp; linarith
  | insert x s hx ih =>
    have hn : x ∉ s := fun h => (lt_irrefl x) (hx x h)
    have hxu := (hb x (mem_insert_self _ _)).2
    rw [card_insert_of_notMem hn, Nat.cast_add, Nat.cast_one]
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simp; linarith
    · have hx' := s.max'_mem hs
      have hsep := hd _ (mem_insert_of_mem hx') x (mem_insert_self _ _) (hx _ hx')
      have hmax := ih (upper := ((s.max' hs : ℕ) : ℝ))
        (hb _ (mem_insert_of_mem hx')).1
        (fun z hz => ⟨(hb z (mem_insert_of_mem hz)).1, by exact_mod_cast s.le_max' z hz⟩)
        (fun a ha b hbe hab => hd a (mem_insert_of_mem ha) b (mem_insert_of_mem hbe) hab)
      linarith

private theorem residue_gap {a b m : ℕ} (hm : Odd m) (ha : Odd a) (hb : Odd b)
    (hab : a < b) (hd : (m : ℤ) ∣ (b : ℤ) - a) : (2 : ℝ) * m ≤ (b : ℝ) - a := by
  rcases hm with ⟨k, hk⟩
  rcases ha with ⟨i, hi⟩
  rcases hb with ⟨j, hj⟩
  rcases hd with ⟨t, ht⟩
  have hmpos : 0 < (m : ℤ) := by exact_mod_cast (by omega : 0 < m)
  have htpos : 0 < t := by
    have : 0 < (m : ℤ) * t := by rw [← ht]; exact sub_pos.mpr (by exact_mod_cast hab)
    exact (mul_pos_iff_of_pos_left hmpos).mp this
  have hmod := congrArg (fun x : ℤ => x % 2) ht
  have hme : (m : ℤ) % 2 = 1 := by omega
  have hae : (a : ℤ) % 2 = 1 := by omega
  have hbe : (b : ℤ) % 2 = 1 := by omega
  change ((b : ℤ) - a) % 2 = ((m : ℤ) * t) % 2 at hmod
  rw [Int.sub_emod, Int.mul_emod, hbe, hae, hme] at hmod
  have htwo : (2 : ℤ) ≤ t := by omega
  have := mul_le_mul_of_nonneg_left htwo hmpos.le
  rw [← ht] at this
  exact_mod_cast (by linarith : 2 * (m : ℤ) ≤ (b : ℤ) - a)

/-- A given odd integer has at most (upper−lower)/(2m) other odd integers of
its residue class in the window. The window can contain an arbitrary subset. -/
theorem residue_neighbors {s : Finset ℕ} {m x : ℕ} {lower upper : ℝ}
    (hm : Odd m) (hx : x ∈ s)
    (hw : ∀ a ∈ s, Odd a ∧ lower ≤ (a : ℝ) ∧ (a : ℝ) ≤ upper) :
    (((s.filter fun a : ℕ => (m : ℤ) ∣ (a : ℤ) - x).erase x).card : ℝ) * (2 * m) ≤
      upper - lower := by
  classical
  let t := s.filter fun a : ℕ => (m : ℤ) ∣ (a : ℤ) - x
  have hxt : x ∈ t := by simp [t, hx]
  have hsep := separated_card (s := t) (lower := lower) (upper := upper)
    (gap := 2 * (m : ℝ)) ((hw x hx).2.1.trans (hw x hx).2.2) (by positivity)
    (fun a ha => (hw a (mem_filter.mp ha).1).2)
    (fun a ha b hb hab => residue_gap hm (hw a (mem_filter.mp ha).1).1
      (hw b (mem_filter.mp hb).1).1 hab (by
        have h := dvd_sub (mem_filter.mp hb).2 (mem_filter.mp ha).2
        convert h using 1; ring))
  change ((t.erase x).card : ℝ) * _ ≤ _
  rw [card_erase_of_mem hxt, Nat.cast_sub (card_pos.mpr ⟨x,hxt⟩), Nat.cast_one]
  exact hsep

def onCongruence (m a b : ℕ) : Prop := a ≠ b ∧ (m : ℤ) ∣ (b : ℤ) - a

instance (m a b : ℕ) : Decidable (onCongruence m a b) := by unfold onCongruence; infer_instance

theorem onCongruence_comm (m a b : ℕ) : onCongruence m a b ↔ onCongruence m b a := by
  unfold onCongruence
  rw [ne_comm, ← dvd_neg, neg_sub]

/-- B/m for ordered distinct pairs, with any nonnegative weights. In the
character application each squared weight is at most the reciprocal prime. -/
theorem ordered_spacing {s : Finset ℕ} {m : ℕ} {lower upper H : ℝ} (w : ℕ → ℝ)
    (hm : Odd m) (hw : ∀ a ∈ s, Odd a ∧ lower ≤ (a : ℝ) ∧ (a : ℝ) ≤ upper)
    (hwidth : lower ≤ upper) (hmass : ∑ a ∈ s, (w a)^2 ≤ H) :
    (∑ a ∈ s, ∑ b ∈ s, if onCongruence m a b then w a * w b else 0)
      ≤ H * (upper-lower) / 2 / m := by
  classical
  have hmpos : 0 < (m : ℝ) := by
    obtain ⟨k, hk⟩ := hm
    exact_mod_cast (by omega : 0 < m)
  let G (a b : ℕ) := if onCongruence m a b then (w a)^2 else 0
  have hrow (a : ℕ) (ha : a ∈ s) :
      ∑ b ∈ s, G a b ≤ (w a)^2 * ((upper-lower)/(2*m)) := by
    have he : (s.filter (onCongruence m a)) = (s.filter fun b : ℕ => (m : ℤ) ∣ (b : ℤ)-a).erase a := by
      ext b
      simp [onCongruence, ne_comm, and_left_comm]
    have hc := residue_neighbors hm ha hw
    have hc' : ((s.filter (onCongruence m a)).card : ℝ) ≤ (upper-lower)/(2*m) := by
      rw [he]; exact (le_div_iff₀ (by positivity)).mpr hc
    simp only [G, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    nlinarith [mul_le_mul_of_nonneg_right hc' (sq_nonneg (w a))]
  have hswap : (∑ a ∈ s, ∑ b ∈ s, G b a) = ∑ a ∈ s, ∑ b ∈ s, G a b := Finset.sum_comm
  have hav : 2 * (∑ a ∈ s, ∑ b ∈ s, if onCongruence m a b then w a * w b else 0)
      ≤ (∑ a ∈ s, ∑ b ∈ s, G a b) + ∑ a ∈ s, ∑ b ∈ s, G b a := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb => by
      unfold G
      by_cases h : onCongruence m a b
      · simp only [ite_eq_left h, ite_eq_left ((onCongruence_comm m a b).mp h)]
        nlinarith [sq_nonneg (w a - w b)]
      · simp [h, mt (onCongruence_comm m a b).mpr h]
  rw [hswap] at hav
  have hh := Finset.sum_le_sum hrow
  rw [← Finset.sum_mul] at hh
  have ht := mul_le_mul_of_nonneg_right hmass (div_nonneg (sub_nonneg.mpr hwidth)
    (show 0 ≤ 2*(m:ℝ) by positivity))
  calc
    _ ≤ H * ((upper-lower)/(2*m)) := by linarith
    _ = _ := by ring

end
end ChenSections.SharedWindows
