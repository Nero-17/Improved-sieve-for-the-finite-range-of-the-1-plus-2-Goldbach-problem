import SprintChordSquare
import OrdinaryTerminalWheel

namespace UnifiedSievePilot

open Finset Real
open scoped Classical

noncomputable section

def sprintTailWheelThirty (bound : ℝ) : Finset ℕ :=
  (range (⌊bound⌋₊ + 1)).filter (fun n => n.Coprime 30)

private def residuesThirty : Finset ℕ := (range 30).filter (fun n => n.Coprime 30)

private theorem residuesThirty_card : residuesThirty.card = 8 := by decide +kernel

private theorem realIndexSum (count : ℕ) : (∑ k ∈ range count, (k : ℝ)) = (count : ℝ) * ((count : ℝ) - 1) / 2 := by
  induction count with
  | zero => simp
  | succ count previous => rw [sum_range_succ, previous, Nat.cast_succ]; ring

private theorem wheelThirty_block {bound : ℝ} {term envelope : ℕ → ℝ}
    (pointwise : ∀ n ∈ sprintTailWheelThirty bound, term n ≤ envelope (n / 30))
    (nonnegative : ∀ k ∈ range (⌊bound⌋₊ / 30 + 1), 0 ≤ envelope k) :
    (∑ n ∈ sprintTailWheelThirty bound, term n) ≤ 8 * ∑ k ∈ range (⌊bound⌋₊ / 30 + 1), envelope k := by
  let encode (n : ℕ) := (n / 30, n % 30)
  let blocks := range (⌊bound⌋₊ / 30 + 1)
  have injection : Set.InjOn encode (sprintTailWheelThirty bound) := by
    intro n hn m hm same
    have quotient := congrArg Prod.fst same
    have residue := congrArg Prod.snd same
    dsimp [encode] at quotient residue
    calc
      n = n % 30 + 30 * (n / 30) := (Nat.mod_add_div n 30).symm
      _ = m % 30 + 30 * (m / 30) := by rw [quotient, residue]
      _ = m := Nat.mod_add_div m 30
  have included : (sprintTailWheelThirty bound).image encode ⊆ blocks ×ˢ residuesThirty := by
    intro pair member
    obtain ⟨n, belongs, rfl⟩ := mem_image.mp member
    obtain ⟨inRange, coprime⟩ := mem_filter.mp belongs
    have residueUnit : (n % 30).Coprime 30 := by
      change (n % 30).gcd 30 = 1
      rw [← Nat.gcd_rec 30 n, Nat.gcd_comm]
      exact coprime
    exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_iff.mpr
      (Nat.div_le_div_right (Nat.lt_succ_iff.mp (mem_range.mp inRange)))),
      mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by decide)), residueUnit⟩⟩
  calc
    _ ≤ ∑ n ∈ sprintTailWheelThirty bound, envelope (n / 30) := sum_le_sum pointwise
    _ = ∑ pair ∈ (sprintTailWheelThirty bound).image encode, envelope pair.1 := by rw [sum_image injection]
    _ ≤ ∑ pair ∈ blocks ×ˢ residuesThirty, envelope pair.1 :=
      sum_le_sum_of_subset_of_nonneg included (fun pair member _ => nonnegative pair.1 (mem_product.mp member).1)
    _ = _ := by rw [sum_product, mul_sum]; simp [residuesThirty_card, blocks]

private theorem lastWheelBlock_le {bound : ℝ} (nonnegative : 0 ≤ bound) :
    (30 : ℝ) * ((⌊bound⌋₊ / 30 : ℕ) : ℝ) ≤ bound := by
  refine le_trans ?_ (Nat.floor_le nonnegative)
  exact_mod_cast Nat.mul_div_le ⌊bound⌋₊ 30

theorem sprintTailWheelThirty_card {bound : ℝ} (nonnegative : 0 ≤ bound) :
    ((sprintTailWheelThirty bound).card : ℝ) ≤ (4 / 15) * bound + 8 := by
  have count := wheelThirty_block (bound := bound) (term := fun _ => 1) (envelope := fun _ => 1)
    (fun _ _ => le_rfl) (fun _ _ => zero_le_one)
  simp only [sum_const, nsmul_eq_mul, mul_one, card_range, Nat.cast_succ] at count
  linarith only [count, lastWheelBlock_le nonnegative]

/-- Coarse but uniform bounds for the two wheel moments in the high
Selberg square. The linear remainder is negligible at the late radius. -/
theorem sprintTailWheelThirty_moments {bound : ℝ} (nonnegative : 0 ≤ bound) :
    (∑ n ∈ sprintTailWheelThirty bound, (bound - (n : ℝ))) ≤ (2 / 15) * bound ^ 2 + 8 * bound ∧
    (∑ n ∈ sprintTailWheelThirty bound, (n : ℝ)) ≤ (2 / 15) * bound ^ 2 + 12 * bound + 240 := by
  let last := ⌊bound⌋₊ / 30
  have blockBound : 30 * (last : ℝ) ≤ bound := lastWheelBlock_le nonnegative
  have lastNN : 0 ≤ (last : ℝ) := Nat.cast_nonneg _
  have coefficientLower (n : ℕ) : (30 : ℝ) * ((n / 30 : ℕ) : ℝ) ≤ n := by
    exact_mod_cast Nat.mul_div_le n 30
  have coefficientUpper (n : ℕ) : (n : ℝ) ≤ 30 * ((n / 30 : ℕ) : ℝ) + 30 := by
    have bound := Nat.mod_lt n (show 0 < 30 by decide)
    have expanded := Nat.mod_add_div n 30
    exact_mod_cast (show n ≤ 30 * (n / 30) + 30 by omega)
  constructor
  · have wheel := wheelThirty_block (envelope := fun k => bound - 30 * (k : ℝ))
      (fun n _ => sub_le_sub_left (coefficientLower n) bound)
      (fun k member => sub_nonneg.mpr ((mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr (Nat.lt_succ_iff.mp (mem_range.mp member))) (by norm_num)).trans blockBound))
    refine wheel.trans ?_
    change 8 * (∑ k ∈ range (last + 1), (bound - 30 * (k : ℝ))) ≤ _
    rw [sum_sub_distrib, ← mul_sum, realIndexSum, sum_const, card_range, nsmul_eq_mul, Nat.cast_succ]
    nlinarith only [sq_nonneg (bound - 30 * (last : ℝ)), lastNN]
  · have wheel := wheelThirty_block (bound := bound) (envelope := fun k => 30 * (k : ℝ) + 30)
      (fun n _ => coefficientUpper n) (fun _ _ => by positivity)
    refine wheel.trans ?_
    change 8 * (∑ k ∈ range (last + 1), (30 * (k : ℝ) + 30)) ≤ _
    rw [sum_add_distrib, ← mul_sum, realIndexSum, sum_const, card_range, nsmul_eq_mul, Nat.cast_succ]
    nlinarith only [mul_nonneg (sub_nonneg.mpr blockBound) (add_nonneg nonnegative
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 30) lastNN)), blockBound]

private theorem harmonicNat_le (n : ℕ) (positive : 0 < n) :
    (∑ k ∈ range n, (1 : ℝ) / ((k : ℝ) + 1)) ≤ 1 + log (n : ℝ) := by
  induction n with
  | zero => omega
  | succ n previous =>
    by_cases zero : n = 0
    · simp [zero]
    have nPositive : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero zero)
    have succPositive : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have step := log_le_sub_one_of_pos (div_pos nPositive succPositive)
    rw [log_div nPositive.ne' succPositive.ne',
      show (n : ℝ) / ((n : ℝ) + 1) - 1 = -(1 / ((n : ℝ) + 1)) by field_simp <;> ring] at step
    rw [sum_range_succ, Nat.cast_succ]
    linarith only [previous (Nat.pos_of_ne_zero zero), step]

theorem sprintTail_primeHarmonic_le {primes : Finset ℕ} {bound : ℝ} (one : 1 ≤ bound)
    (facts : ∀ p ∈ primes, p.Prime ∧ (p : ℝ) ≤ bound) :
    (∑ p ∈ primes, (1 : ℝ) / (p : ℝ)) ≤ 1 + log bound := by
  have nonnegative : 0 ≤ bound := zero_le_one.trans one
  let shifted := primes.image (fun p => p - 1)
  have injection : Set.InjOn (fun p : ℕ => p - 1) primes := by
    intro p pMember q qMember equal
    change p - 1 = q - 1 at equal
    have hp := (facts p pMember).1.pos
    have hq := (facts q qMember).1.pos
    omega
  have included : shifted ⊆ range ⌊bound⌋₊ := by
    intro p member
    obtain ⟨q, belongs, rfl⟩ := mem_image.mp member
    have upper := Nat.le_floor (facts q belongs).2
    exact mem_range.mpr (by have := (facts q belongs).1.pos; omega)
  have floorPos : 0 < ⌊bound⌋₊ := Nat.le_floor (by exact_mod_cast one)
  calc
    _ = ∑ k ∈ shifted, (1 : ℝ) / ((k : ℝ) + 1) := by
      unfold shifted
      rw [sum_image injection]
      apply sum_congr rfl
      intro p member
      rw [Nat.cast_sub (facts p member).1.one_le, Nat.cast_one, sub_add_cancel]
    _ ≤ ∑ k ∈ range ⌊bound⌋₊, (1 : ℝ) / ((k : ℝ) + 1) :=
      sum_le_sum_of_subset_of_nonneg included (fun _ _ _ => by positivity)
    _ ≤ _ := (harmonicNat_le _ floorPos).trans (add_le_add_right
      (log_le_log (Nat.cast_pos.mpr floorPos) (Nat.floor_le nonnegative)) 1)

#print axioms sprintTailWheelThirty_moments
#print axioms sprintTail_primeHarmonic_le

end

end UnifiedSievePilot
