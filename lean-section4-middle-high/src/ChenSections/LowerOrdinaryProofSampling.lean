import ChenSections.LowerOrdinaryProof

/-! The odd-multiple sampling estimate used for high square moduli in the
ordinary upper sieve of Section 2. -/

namespace ChenSections.LowerOrdinaryProof

open LowerArithmetic LowerCounting
open scoped ArithmeticFunction.vonMangoldt BigOperators Classical
noncomputable section

theorem odd_quadratic_sample_formula (k : ℕ) (h : ℝ) :
    (∑ j ∈ Finset.range k, ((2*(j : ℝ)+1)*h)*(1-(2*(j : ℝ)+1)*h)) =
      h*(k : ℝ)^2 - h^2 * k * (4*(k : ℝ)^2-1)/3 := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

theorem odd_quadratic_sample_bound {h : ℝ} (hh : 0 < h) (k : ℕ)
    (hstop : ∀ j < k, (2*(j : ℝ)+1)*h ≤ 1) :
    (∑ j ∈ Finset.range k, ((2*(j : ℝ)+1)*h)*(1-(2*(j : ℝ)+1)*h)) ≤
      1/(12*h)+1/4 := by
  have hpos : 0 ≤ (1 : ℝ)/(12*h) := by positivity
  rcases k with _ | k
  · rw [Finset.sum_range_zero]
    linarith
  rcases k with _ | k
  · rw [Finset.sum_range_succ, Finset.sum_range_zero]
    simp only [Nat.cast_zero, mul_zero, zero_add, one_mul]
    nlinarith [sq_nonneg (h-1/2)]
  have h₁ := hstop 1 (by omega)
  have h₂ := hstop (k+1) (by omega)
  push_cast at h₁ h₂
  have hkh : ((k : ℝ)+2)*h ≤ 1 := by
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hh.le]
  have hcharge : ((k : ℝ)+2)*h^2/3 ≤ 1/4 := by
    nlinarith [mul_le_mul_of_nonneg_right hkh hh.le]
  have hnon : 0 ≤ (2*h*((k : ℝ)+2)-1)^2 * (4*h*((k : ℝ)+2)+1)/(12*h) := by positivity
  rw [odd_quadratic_sample_formula]
  push_cast
  have hid :
      h*((k : ℝ)+1+1)^2 - h^2*((k : ℝ)+1+1)*(4*((k : ℝ)+1+1)^2-1)/3 =
      1/(12*h) - (2*h*((k : ℝ)+2)-1)^2*(4*h*((k : ℝ)+2)+1)/(12*h) +
        ((k : ℝ)+2)*h^2/3 := by field_simp; ring
  linarith

private theorem index_lt_sample_count {N d j : ℕ} (hd : 0 < d) :
    j < (N/d+1)/2 ↔ (2*j+1)*d ≤ N := by
  rw [← Nat.le_div_iff_mul_le hd]
  omega

theorem odd_multiples_eq_image {N d : ℕ} (hd : Odd d) :
    (Finset.Icc 1 N).filter (fun m => Odd m ∧ d ∣ m) =
      (Finset.range ((N/d+1)/2)).image (fun j => (2*j+1)*d) := by
  have hdpos : 0 < d := by obtain ⟨a,ha⟩ := hd; omega
  ext m
  constructor
  · intro hm
    obtain ⟨hM, ho, hc, heq⟩ := Finset.mem_filter.mp hm
    have hodd : Odd hc := by
      have h := Nat.odd_mul.mp (show Odd (d*hc) by simpa only [← heq] using ho)
      exact h.2
    obtain ⟨j,hj⟩ := hodd
    have hmj : (2*j+1)*d = m := by rw [heq,hj,mul_comm d]
    exact Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr
      ((index_lt_sample_count hdpos).mpr (hmj ▸ (Finset.mem_Icc.mp hM).2)), hmj⟩
  · intro hm
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hm
    have hodd : Odd (2*j+1) := ⟨j,rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos (by omega) hdpos,
        (index_lt_sample_count hdpos).mp (Finset.mem_range.mp hj)⟩,
      hodd.mul hd, dvd_mul_left _ _⟩

/-- Uniform majorant for the exact lattice of odd multiples of d. -/
theorem odd_multiples_quadratic_bound {N d : ℕ} (hN : 0 < N) (hd : Odd d) :
    (∑ m ∈ (Finset.Icc 1 N).filter (fun m => Odd m ∧ d ∣ m),
      ((m : ℝ)/N)*(1-(m : ℝ)/N)) ≤ (N : ℝ)/(12*d)+1/4 := by
  have hdpos : 0 < d := by obtain ⟨j,hj⟩ := hd; omega
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hdr : (0 : ℝ) < d := by exact_mod_cast hdpos
  have hstop (j : ℕ) (hj : j < (N/d+1)/2) : (2*(j : ℝ)+1)*((d : ℝ)/N) ≤ 1 := by
    rw [← mul_div_assoc, div_le_one hNr]
    exact_mod_cast (index_lt_sample_count hdpos).mp hj
  rw [odd_multiples_eq_image hd, Finset.sum_image]
  · have h := odd_quadratic_sample_bound (div_pos hdr hNr) _ hstop
    convert h using 1
    · refine Finset.sum_congr rfl fun j _ => ?_
      push_cast
      ring
    · field_simp
  · intro i _ j _ hij
    have := Nat.eq_of_mul_eq_mul_right hdpos hij
    omega

private theorem odd_complement {N n : ℕ} (he : Even N) (hn : n < N) (hc : n.Coprime N) :
    Odd (N-n) := by
  rw [← Nat.not_even_iff_odd]
  intro hbad
  obtain ⟨k,hk⟩ := he
  obtain ⟨j,hj⟩ := hbad
  have h := Nat.dvd_gcd (show 2 ∣ n by omega) (show 2 ∣ N by omega)
  rw [hc.gcd_eq_one] at h
  norm_num at h

/-- The exact sifted Mangoldt progression at every odd modulus d.
Specializing to d=q² gives the two odd-multiple rows of the paper. -/
theorem siftedProgression_odd_multiples_bound {N d : ℕ} (hN : 0 < N) (he : Even N) (hd : Odd d) :
    siftedProgression N d ≤ Real.log (N : ℝ)*((N : ℝ)/(12*d)+1/4) := by
  classical
  let terms := (rawSurvivors N).filter (fun n => d ∣ N-n)
  let odds := (Finset.Icc 1 N).filter (fun m => Odd m ∧ d ∣ m)
  let quadratic (m : ℕ) := ((m : ℝ)/N)*(1-(m : ℝ)/N)
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hlog : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  have hquad (n : ℕ) (hn : n ≤ N) : 0 ≤ quadratic n := by
    exact mul_nonneg (by positivity) (sub_nonneg.mpr ((div_le_one hNr).2 (by exact_mod_cast hn)))
  have hsub : terms.image (N-·) ⊆ odds := by
    intro m hm
    obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp hm
    obtain ⟨hs,hdvd⟩ := Finset.mem_filter.mp hn
    obtain ⟨hmem,hc,_⟩ := Finset.mem_filter.mp hs
    have hlt := Finset.mem_range.mp hmem
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.sub_pos_of_lt hlt,Nat.sub_le _ _⟩,
      odd_complement he hlt hc,hdvd⟩
  have hpoint (n : ℕ) (hn : n ∈ terms) : mangoldtWeight N n ≤ Real.log (N : ℝ)*quadratic (N-n) := by
    have hlt := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).1
    have hMangoldt : Λ n ≤ Real.log (N : ℝ) := by
      by_cases h0 : n = 0
      · simpa [h0] using hlog
      exact ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log
        (by exact_mod_cast Nat.pos_of_ne_zero h0) (by exact_mod_cast hlt.le))
    have hsym : quadratic (N-n) = quadratic n := by
      dsimp [quadratic]
      rw [Nat.cast_sub hlt.le]
      field_simp
      ring
    rw [hsym]
    exact (mul_assoc _ _ _).le.trans (mul_le_mul_of_nonneg_right hMangoldt (hquad n hlt.le))
  unfold siftedProgression
  rw [← Finset.sum_filter]
  calc
    _ ≤ ∑ n ∈ terms, Real.log (N : ℝ) * quadratic (N-n) := Finset.sum_le_sum hpoint
    _ = ∑ m ∈ terms.image (N-·), Real.log (N : ℝ) * quadratic m := by
      rw [Finset.sum_image]
      intro a ha b hb hab
      have ha' := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1
      have hb' := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).1
      change N-a = N-b at hab
      omega
    _ ≤ ∑ m ∈ odds, Real.log (N : ℝ) * quadratic m :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun m hm _ =>
        mul_nonneg hlog (hquad m (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).2))
    _ = _ := (Finset.mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (odd_multiples_quadratic_bound hN hd) hlog

theorem progression_zero_of_large_modulus {N d : ℕ} (hd : N < d) : siftedProgression N d = 0 := by
  unfold siftedProgression
  apply Finset.sum_eq_zero
  intro n hn
  have hlt := Finset.mem_range.mp (Finset.mem_filter.mp hn).1
  have hnot : ¬ d ∣ N-n := fun h => (not_le_of_gt hd)
    ((Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) h).trans (Nat.sub_le N n))
  rw [ite_eq_right hnot]

private theorem reciprocal_square_interval (k : ℕ) (hk : 0 < k) (t : ℕ) :
    (∑ j ∈ Finset.range t, 1 / ((k : ℝ)+j+1)^2) ≤ 1/(k : ℝ) - 1/((k : ℝ)+t) := by
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ]
    have hpos : 0 < (k : ℝ)+t := by positivity
    have hstep : 1 / ((k : ℝ)+t+1)^2 ≤ 1/((k : ℝ)+t) - 1/((k : ℝ)+t+1) := by
      field_simp
      nlinarith [sq_nonneg ((k : ℝ)+t)]
    rw [← add_assoc (k : ℝ) (t : ℝ) 1]
    linarith

/-- The unrestricted reciprocal-square tail on every finite prime set in
the large-square sampling estimate. No primality assumption is needed. -/
theorem reciprocal_square_tail (S : Finset ℕ) {y : ℝ} (hy : 1 < y)
    (hS : ∀ p ∈ S, y < (p : ℝ)) :
    (∑ p ∈ S, 1/(p : ℝ)^2) ≤ 1/(y-1) := by
  classical
  let k := ⌊y⌋₊
  let T := S.sup id
  have hk : 0 < k := Nat.le_floor (by simpa using hy.le : ((1 : ℕ) : ℝ) ≤ y)
  have hkfloor : (k : ℝ) ≤ y := Nat.floor_le (by linarith)
  have hsub : S ⊆ (Finset.range T).image (fun j => k+j+1) := by
    intro p hp
    have hkp : k < p := by exact_mod_cast hkfloor.trans_lt (hS p hp)
    have hTp : p ≤ T := Finset.le_sup (f := id) hp
    exact Finset.mem_image.mpr ⟨p-k-1, Finset.mem_range.mpr (by omega), by omega⟩
  have hupper : 1 / (k : ℝ) ≤ 1 / (y-1) := one_div_le_one_div_of_le (by linarith)
    (by have h := Nat.lt_floor_add_one y; change y-1 ≤ (⌊y⌋₊ : ℕ); linarith)
  calc
    _ ≤ ∑ p ∈ (Finset.range T).image (fun j => k+j+1), 1/(p : ℝ)^2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ = ∑ j ∈ Finset.range T, 1/((k : ℝ)+j+1)^2 := by
      rw [Finset.sum_image]
      · apply Finset.sum_congr rfl
        intro j _
        push_cast
        rfl
      · intro i _ j _ heq
        change k+i+1 = k+j+1 at heq
        omega
    _ ≤ 1/(k : ℝ) - 1/((k : ℝ)+T) := reciprocal_square_interval k hk T
    _ ≤ _ := le_trans (sub_le_self _ (by positivity)) hupper

end
end ChenSections.LowerOrdinaryProof
