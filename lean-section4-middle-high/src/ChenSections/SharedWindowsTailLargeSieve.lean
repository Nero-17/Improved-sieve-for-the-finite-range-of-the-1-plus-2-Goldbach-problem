import ChenSections.SharedWindowsTailDyadic
import ChenSections.SharedWindowsTailConductor
import ChenSections.SharedWindowsTailHarmonic
import ChenSections.UpperErrorLargeSieve
import ChenSections.UpperErrors

namespace ChenSections.TailConductor

open Finset Real ChenSections.PrimitiveCharacters
open scoped Classical
noncomputable section

/-- The primitive row sum at a single cofactor. The coefficient functions
may already contain the two masks imposed by that cofactor. -/
theorem large_conductor_sum {M N : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N)
    {X Y H R c : ℝ} (hmx : (M:ℝ) ≤ X) (hny : (N:ℝ) ≤ Y)
    (hR : 1 ≤ R) (hc : 1 ≤ c) (hHp : 0 < H) (hH : 2 ≤ Real.log H)
    (s : Finset ℕ) (hs : ∀ r ∈ s, R ≤ (r:ℝ) ∧ (r:ℝ) ≤ H/c)
    (J K : ℤ) (a : Fin M → ℂ) (b : Fin N → ℂ)
    (ha : ∀ i, ‖a i‖ ≤ 1) (hb : ∀ j, ‖b j‖ ≤ 1) :
    (∑ r ∈ s, (1/(r.totient:ℝ))*∑ χ ∈ primitiveFamily r,
        ‖UpperErrorLargeSieve.column J a χ‖ * ‖UpperErrorLargeSieve.column K b χ‖) ≤
      (12*√(X*Y))*(2*H/c) +
      (√12*(√X+√Y)*√(X*Y))*(2*Real.log H) + (X*Y)*(2/R) := by
  have hRp : 0 < R := by linarith
  have hX := (Nat.cast_nonneg (α := ℝ) M).trans hmx
  have hY := (Nat.cast_nonneg (α := ℝ) N).trans hny
  apply dyadic_aggregate s _ hR hc hHp hH hs (by positivity) (by positivity) (by positivity)
  intro j hj
  let radius : ℝ := 2^j*R
  have hpow : (1:ℝ) ≤ 2^j := one_le_pow₀ (by norm_num)
  have hradius : 1 ≤ radius := one_le_mul_of_one_le_of_one_le hpow hR
  have hpos : 0 < radius := by linarith
  have hsize (r : ℕ) (hr : r ∈ s.filter (fun r => dyadicIndex R r = j)) :
      radius ≤ (r:ℝ) ∧ (r:ℝ) < 2*radius := by
    obtain ⟨hrs,hrj⟩ := mem_filter.mp hr
    simpa only [radius, hrj] using dyadicIndex_mem hRp (hs r hrs).1
  have hls := UpperErrorLargeSieve.rectangle_norm_bound M N ⌊2*radius⌋₊ hM hN
    (Nat.le_floor (by simpa using (show (1:ℝ) ≤ 2*radius by linarith))) radius X Y hpos hmx hny
    (Nat.floor_le (by positivity)) (s.filter (fun r => dyadicIndex R r = j))
    (fun r hr => mem_Icc.mpr ⟨by exact_mod_cast hradius.trans (hsize r hr).1,
      Nat.le_floor (hsize r hr).2.le⟩) (fun r hr => (hsize r hr).1)
    primitiveFamily (fun q _ χ hχ => by simpa [primitiveFamily] using hχ) J K a b ha hb
  have hquad : (X+4*radius^2)*(Y+4*radius^2)*(X*Y) ≤
      (X+12*radius^2)*(Y+12*radius^2)*(X*Y) := by
    gcongr <;> norm_num
  refine (hls.trans (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt hquad) hpos.le)).trans ?_
  calc
    √((X+12*radius^2)*(Y+12*radius^2)*(X*Y))/radius ≤ _ :=
      UpperErrors.dyadic_large_sieve_bound X Y radius hX hY hpos
    _ = _ := by dsimp [radius]; ring

/-- Sum the leading 1/s₀ term and the remaining common term over the
actual odd squarefree cofactors, including their normalized 1/φ(s₀). -/
theorem sum_cofactor_bounds {H : ℕ} (hH : 10 ≤ Real.log H) (s : Finset ℕ)
    (hs : ∀ n ∈ s, Squarefree n ∧ Odd n ∧ n ≤ H) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (value : ℕ → ℝ) (h : ∀ n ∈ s, value n ≤ A/(n:ℝ) + B) :
    (∑ n ∈ s, value n / (n.totient:ℝ)) ≤ 3*A + 1.1*Real.log H*B := by
  have h₁ := TailHarmonic.squarefree_weight_lt_three s (fun n hn => (hs n hn).1)
  have h₂ := TailHarmonic.odd_reciprocal_totient hH s hs
  calc
    _ ≤ ∑ n ∈ s, (A/(n:ℝ)+B)/(n.totient:ℝ) :=
      sum_le_sum fun n hn => div_le_div_of_nonneg_right (h n hn) (Nat.cast_nonneg _)
    _ = (∑ n ∈ s, 1/((n:ℝ)*n.totient))*A + (∑ n ∈ s, 1/(n.totient:ℝ))*B := by
      rw [sum_mul, sum_mul, ← sum_add_distrib]
      apply sum_congr rfl; intro n hn; ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right h₁.le hA) (mul_le_mul_of_nonneg_right h₂ hB)

/-- Full large-conductor contribution for the two actual primitive columns.
Both arithmetic masks and the conductor cutoff survive until application of
the large sieve. This is the three-term estimate immediately before (tail-rect). -/
theorem total_large_conductor_sum {M N H : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N)
    {X Y R : ℝ} (hmx : (M:ℝ) ≤ X) (hny : (N:ℝ) ≤ Y)
    (hR : 1 ≤ R) (hH : 10 ≤ Real.log H) (J K : ℤ) (a : Fin M → ℂ) (b : Fin N → ℂ)
    (ha : ∀ i, ‖a i‖ ≤ 1) (hb : ∀ j, ‖b j‖ ≤ 1) :
    (∑ c ∈ cofactors H, ∑ r ∈ (conductors H c).filter (fun r : ℕ => R ≤ (r:ℝ)),
      primitiveColumnCost Finset.univ Finset.univ (fun i => J+i.val) (fun j => K+j.val) a b c r) ≤
      72*H*√(X*Y) + 2*√12*(√X+√Y)*√(X*Y)*1.1*(Real.log H)^2 + 2.2*(X*Y)*Real.log H/R := by
  classical
  have hHp : 0 < (H:ℝ) := by
    have hne : H ≠ 0 := by rintro rfl; norm_num at hH
    exact_mod_cast Nat.pos_of_ne_zero hne
  have hX := (Nat.cast_nonneg (α := ℝ) M).trans hmx
  have hY := (Nat.cast_nonneg (α := ℝ) N).trans hny
  have hRp : 0 < R := by linarith
  have hlog : 0 ≤ Real.log H := by linarith
  let rows (c : ℕ) := (conductors H c).filter (fun r : ℕ => R ≤ (r:ℝ))
  let left (c : ℕ) := mask c (fun i : Fin M => J+i.val) a
  let right (c : ℕ) := mask c (fun j : Fin N => K+j.val) b
  let value (c : ℕ) := ∑ r ∈ rows c, (1/(r.totient:ℝ)) * ∑ χ ∈ primitiveFamily r,
    ‖UpperErrorLargeSieve.column J (left c) χ‖ * ‖UpperErrorLargeSieve.column K (right c) χ‖
  have hbound := sum_cofactor_bounds hH (cofactors H) (fun c hc =>
    ⟨(mem_filter.mp hc).2.1,(mem_filter.mp hc).2.2,(mem_Icc.mp (mem_filter.mp hc).1).2⟩)
    (A := 24*H*√(X*Y)) (B := 2*√12*(√X+√Y)*√(X*Y)*Real.log H+2*(X*Y)/R)
    (by positivity) (by positivity) value (by
      intro c hc
      have hc1 := (mem_Icc.mp (mem_filter.mp hc).1).1
      have hcpos : 0 < c := hc1
      have hreal : (1:ℝ) ≤ c := by exact_mod_cast hc1
      have hl := large_conductor_sum hM hN hmx hny hR hreal hHp (by linarith)
        (rows c) (fun r hr => by
          obtain ⟨hrc, hmin⟩ := mem_filter.mp hr
          have hnr := (mem_Icc.mp (mem_filter.mp hrc).1).2
          have hm := (Nat.le_div_iff_mul_le hcpos).mp hnr
          exact ⟨hmin, (le_div_iff₀ (by positivity)).mpr (by exact_mod_cast hm)⟩)
        J K (left c) (right c) (fun i => by
          dsimp [left,mask]; split_ifs <;> simp [ha])
        (fun j => by dsimp [right,mask]; split_ifs <;> simp [hb])
      exact hl.trans_eq (by ring))
  calc
    _ = ∑ c ∈ cofactors H, value c / c.totient := by
      apply sum_congr rfl; intro c hc
      dsimp only [value]
      rw [sum_div]
      apply sum_congr rfl; intro r hr
      unfold primitiveColumnCost
      rw [one_div_mul_eq_div]
      rfl
    _ ≤ _ := hbound.trans_eq (by ring)

end
end ChenSections.TailConductor
