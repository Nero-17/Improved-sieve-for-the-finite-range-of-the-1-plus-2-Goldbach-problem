import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Dyadic blocks for the primitive-conductor large sieve in §3. -/
namespace ChenSections.TailConductor

open Finset Real
noncomputable section

theorem dyadic_cover {R x : ℝ} (hR : 0 < R) (hx : R ≤ x) :
    ∃ j : ℕ, 2^j * R ≤ x ∧ x < 2 * (2^j * R) := by
  obtain ⟨j,hl,hu⟩ := exists_nat_pow_near (x := x/R) (y := (2:ℝ))
    ((one_le_div hR).mpr hx) (by norm_num)
  refine ⟨j, (le_div_iff₀ hR).mp hl, ?_⟩
  have he := (div_lt_iff₀ hR).mp hu
  rw [pow_succ] at he
  linarith

def dyadicIndex (R : ℝ) (x : ℕ) : ℕ :=
  if h : 0 < R ∧ R ≤ (x:ℝ) then (dyadic_cover h.1 h.2).choose else 0

theorem dyadicIndex_mem {R : ℝ} {x : ℕ} (hR : 0 < R) (hx : R ≤ x) :
    2^(dyadicIndex R x)*R ≤ (x:ℝ) ∧ (x:ℝ) < 2*(2^(dyadicIndex R x)*R) := by
  simp only [dyadicIndex, dite_eq_left (show 0 < R ∧ R ≤ x from ⟨hR,hx⟩)]
  exact (dyadic_cover hR hx).choose_spec

theorem sum_dyadic_partition {s : Finset ℕ} (R : ℝ) (value : ℕ → ℝ) :
    ∑ r ∈ s, value r = ∑ j ∈ s.image (dyadicIndex R),
      ∑ r ∈ s.filter (fun r => dyadicIndex R r = j), value r := by
  classical
  rw [Finset.sum_fiberwise_of_maps_to (fun r hr => mem_image_of_mem _ hr)]

private theorem powers_two_sum (k : ℕ) : ∑ j ∈ range k, (2:ℝ)^j = 2^k-1 := by
  induction k with
  | zero => simp
  | succ k ih => rw [sum_range_succ, ih, pow_succ]; ring

private theorem reciprocal_two_sum (k : ℕ) : ∑ j ∈ range k, 1/(2:ℝ)^j = 2-2/2^k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [sum_range_succ, ih, pow_succ]
    field_simp
    ring

/-- All three summations needed at fixed s₀. The set can omit any empty
dyadic blocks and need not consist of consecutive indices. -/
theorem dyadic_totals (s : Finset ℕ) {R H c : ℝ} (hR : 1 ≤ R) (hc : 1 ≤ c)
    (hHp : 0 < H) (hH : 2 ≤ Real.log H) (hs : ∀ j ∈ s, 2^j*R ≤ H/c) :
    (∑ j ∈ s, 2^j*R) ≤ 2*H/c ∧
      (∑ j ∈ s, 1/(2^j*R)) ≤ 2/R ∧ (s.card:ℝ) ≤ 2*Real.log H := by
  have hRp : 0 < R := by linarith
  have hcp : 0 < c := by linarith
  by_cases he : s.Nonempty
  · let m := s.max' he
    have hmem : m ∈ s := s.max'_mem he
    have hsub : s ⊆ range (m+1) := fun j hj => mem_range.mpr (by
      have := s.le_max' j hj
      dsimp [m]; omega)
    have hlast := hs m hmem
    constructor
    · calc
        _ ≤ ∑ j ∈ range (m+1), (2:ℝ)^j*R :=
          sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => by positivity)
        _ = (2^(m+1)-1)*R := by rw [← sum_mul, powers_two_sum]
        _ ≤ _ := by
          rw [pow_succ, show 2*H/c = 2*(H/c) by ring]
          nlinarith only [hlast, hRp]
    constructor
    · calc
        _ ≤ ∑ j ∈ range (m+1), 1/((2:ℝ)^j*R) :=
          sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => by positivity)
        _ = (2-2/2^(m+1))/R := by
          simp only [← div_div, ← sum_div, reciprocal_two_sum]
        _ ≤ _ := div_le_div_of_nonneg_right (sub_le_self _ (by positivity)) hRp.le
    · have hpowpos : (0:ℝ) < 2^m := by positivity
      have hpow : (2:ℝ)^m ≤ H := by
        have hlast' := (le_div_iff₀ hcp).mp hlast
        have h₁ := mul_le_mul_of_nonneg_left hR hpowpos.le
        have h₂ := mul_le_mul_of_nonneg_left hc (mul_nonneg hpowpos.le hRp.le)
        linarith
      have hlog := Real.log_le_log hpowpos hpow
      rw [Real.log_pow] at hlog
      have hcard : (s.card:ℝ) ≤ m+1 := by
        exact_mod_cast (card_le_card hsub).trans_eq (card_range _)
      have hln : (2/3:ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      nlinarith [mul_le_mul_of_nonneg_left hln (Nat.cast_nonneg (α := ℝ) m)]
  · have hs' : s = ∅ := not_nonempty_iff_eq_empty.mp he
    subst s
    simp only [sum_empty, card_empty, Nat.cast_zero]
    exact ⟨by positivity, by positivity, by linarith⟩

/-- Sum the three contributions from the individual large-sieve blocks.
The set of conductors can be restricted by any arithmetic conditions. -/
theorem dyadic_aggregate (s : Finset ℕ) (value : ℕ → ℝ) {R H c A B C : ℝ}
    (hR : 1 ≤ R) (hc : 1 ≤ c) (hHp : 0 < H) (hH : 2 ≤ Real.log H)
    (hcond : ∀ r ∈ s, R ≤ (r:ℝ) ∧ (r:ℝ) ≤ H/c)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hblock : ∀ j ∈ s.image (dyadicIndex R),
      (∑ r ∈ s.filter (fun r => dyadicIndex R r = j), value r) ≤
        A*(2^j*R) + B + C*(1/(2^j*R))) :
    (∑ r ∈ s, value r) ≤ A*(2*H/c) + B*(2*Real.log H) + C*(2/R) := by
  let blocks := s.image (dyadicIndex R)
  have hRp : 0 < R := by linarith
  have ht := dyadic_totals blocks hR hc hHp hH (fun j hj => by
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hj
    exact (dyadicIndex_mem hRp (hcond r hr).1).1.trans (hcond r hr).2)
  rw [sum_dyadic_partition R value]
  refine (sum_le_sum hblock).trans ?_
  change (∑ j ∈ blocks, (A*(2^j*R)+B+C*(1/(2^j*R)))) ≤ _
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, sum_const, nsmul_eq_mul]
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left ht.1 hA)
      (by simpa only [mul_comm B] using mul_le_mul_of_nonneg_right ht.2.2 hB))
    (mul_le_mul_of_nonneg_left ht.2.1 hC)

end
end ChenSections.TailConductor
