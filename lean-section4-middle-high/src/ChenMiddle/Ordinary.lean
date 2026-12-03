import ChenSections.LowerOrdinaryProofTail

/-! Finite ordinary sieve for both weights and arbitrary cutoffs in Section 4. -/
namespace ChenMiddle.Ordinary
open ChenSections.LowerCounting ChenSections.LowerOrdinaryProof
open scoped ArithmeticFunction.vonMangoldt BigOperators Classical
noncomputable section

inductive Shape where
  | linear
  | quadratic
  deriving DecidableEq

def Shape.value : Shape → ℝ → ℝ
  | .linear, x => 1-x
  | .quadratic, x => x*(1-x)

def Shape.maximum : Shape → ℝ
  | .linear => 1
  | .quadratic => 1/4

def Shape.normalization : Shape → ℝ
  | .linear => 2
  | .quadratic => 6

theorem Shape.maximum_pos (s : Shape) : 0 < s.maximum := by cases s <;> norm_num [Shape.maximum]
theorem Shape.maximum_le_one (s : Shape) : s.maximum ≤ 1 := by cases s <;> norm_num [Shape.maximum]
theorem Shape.normalization_pos (s : Shape) : 0 < s.normalization := by cases s <;> norm_num [Shape.normalization]

theorem Shape.value_nonneg (s : Shape) {x : ℝ} (hx : 0≤x) (hx' : x≤1) : 0≤s.value x := by
  cases s with
  | linear => exact sub_nonneg.mpr hx'
  | quadratic => exact mul_nonneg hx (sub_nonneg.mpr hx')

theorem Shape.value_le_maximum (s : Shape) {x : ℝ} (hx : 0≤x) : s.value x ≤ s.maximum := by
  cases s with
  | linear => exact sub_le_self _ hx
  | quadratic => dsimp [Shape.value,Shape.maximum]; nlinarith [sq_nonneg (x-1/2)]

def weight (s : Shape) (N n : ℕ) := Λ n*s.value ((n:ℝ)/N)

def rawInputs (N : ℕ) (z : ℝ) : Finset ℕ :=
  (Finset.range N).filter (fun n => n.Coprime N ∧ ∀ p ∈ (N-n).primeFactors, z < (p:ℝ))

def sifted (s : Shape) (N : ℕ) (z : ℝ) (d : ℕ) : ℝ :=
  ∑ n ∈ rawInputs N z, if d ∣ N-n then weight s N n else 0

def scale (s : Shape) (N : ℕ) (volume : ℝ) := ((N:ℝ)/s.normalization)*volume

def smallPrimes (N : ℕ) (z : ℝ) : Finset ℕ :=
  (Finset.range (⌊z⌋₊+1)).filter fun p => p.Prime ∧ 3 ≤ p ∧ ¬ p ∣ N

def volume (N : ℕ) (z : ℝ) : ℝ := ∏ p ∈ smallPrimes N z, (1-1/((p:ℝ)-1))

theorem volume_pos (N : ℕ) (z : ℝ) : 0 < volume N z := by
  apply Finset.prod_pos
  intro p hp
  have h : (3:ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.mp hp).2.2.1
  exact sub_pos.mpr ((div_lt_one (by linarith)).mpr (by linarith))

/-- The product over every odd prime up to z supplies the common denominator
bound in the verifier. -/
theorem all_prime_volume_le (N : ℕ) (z : ℝ) : volume 1 z ≤ volume N z := by
  apply ChenSections.LowerOrdinary.survival_product_subset
  · intro p hp
    obtain ⟨hcap,hprime,h3,_⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨hcap,hprime,h3,hprime.not_dvd_one⟩
  · intro p hp
    exact (Finset.mem_filter.mp hp).2.2.1

theorem scale_pos (s : Shape) {N : ℕ} (hN : 0<N) {v : ℝ} (hv : 0<v) :
    0 < scale s N v := mul_pos (div_pos (Nat.cast_pos.mpr hN) s.normalization_pos) hv

theorem weight_nonneg (s : Shape) {N n : ℕ} (hn : n<N) : 0 ≤ weight s N n := by
  have hN : 0<(N:ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hn)
  exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (s.value_nonneg (by positivity)
    ((div_le_one hN).mpr (by exact_mod_cast hn.le)))

theorem weight_le (s : Shape) (N n : ℕ) : weight s N n ≤ s.maximum*Λ n := by
  rw [mul_comm s.maximum]
  exact mul_le_mul_of_nonneg_left (s.value_le_maximum (by positivity)) ArithmeticFunction.vonMangoldt_nonneg

theorem weight_le_log (s : Shape) {N n : ℕ} (hn : n<N) : weight s N n ≤ s.maximum*Real.log N := by
  apply (weight_le ..).trans
  apply mul_le_mul_of_nonneg_left _ s.maximum_pos.le
  rcases Nat.eq_zero_or_pos n with rfl | h
  · simpa using Real.log_nonneg (Nat.one_le_cast.mpr hn)
  · exact ArithmeticFunction.vonMangoldt_le_log.trans
      (Real.log_le_log (Nat.cast_pos.mpr h) (by exact_mod_cast hn.le))

theorem sifted_nonneg (s : Shape) (N : ℕ) (z : ℝ) (d : ℕ) : 0≤sifted s N z d :=
  Finset.sum_nonneg fun n hn => by
    split
    · exact weight_nonneg s (Finset.mem_range.mp (Finset.mem_filter.mp hn).1)
    · exact le_rfl

theorem sifted_zero_of_large {N d : ℕ} (hd : N<d) (s : Shape) (z : ℝ) : sifted s N z d = 0 := by
  unfold sifted
  apply Finset.sum_eq_zero
  intro n hn
  have hlt := Finset.mem_range.mp (Finset.mem_filter.mp hn).1
  exact if_neg fun h => (not_le_of_gt hd) ((Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) h).trans (Nat.sub_le ..))

theorem sifted_zero_of_ramified {N p d : ℕ} (hp : p.Prime) (hN : p∣N) (hd : p∣d)
    (s : Shape) (z : ℝ) : sifted s N z d = 0 := by
  unfold sifted
  apply Finset.sum_eq_zero
  intro n hn
  obtain ⟨hnr,hcop,_⟩ := Finset.mem_filter.mp hn
  apply if_neg
  intro h
  have hdn : p ∣ n := by
    rw [← Nat.sub_sub_self (Finset.mem_range.mp hnr).le]
    exact Nat.dvd_sub hN (hd.trans h)
  exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hdn hN)

theorem odd_complement {N n : ℕ} (he : Even N) (hlt : n<N) (hc : n.Coprime N) : Odd (N-n) := by
  rw [← Nat.not_even_iff_odd]
  intro h
  obtain ⟨r,hr⟩ := he
  obtain ⟨s,hs⟩ := h
  have hd := Nat.dvd_gcd (show 2∣n by omega) (show 2∣N by omega)
  rw [hc.gcd_eq_one] at hd
  norm_num at hd

end
end ChenMiddle.Ordinary
