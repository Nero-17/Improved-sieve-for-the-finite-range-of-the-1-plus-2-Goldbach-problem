import ChenSections.LowerOrdinaryProofSampling
import ChenSections.LowerOrdinaryProofBudget

/-! The true zero progressions, effective square support and the summed
large-square sampling error in the ordinary sieve. -/

namespace ChenSections.LowerOrdinaryProof

open LowerArithmetic LowerCounting Manuscript
open scoped BigOperators Classical
noncomputable section

theorem progression_zero_of_prime_divides {N p d : ℕ} (hp : p.Prime)
    (hN : p ∣ N) (hd : p ∣ d) : siftedProgression N d = 0 := by
  unfold siftedProgression
  apply Finset.sum_eq_zero
  intro n hn
  have hlt := Finset.mem_range.mp (Finset.mem_filter.mp hn).1
  have hcop := (Finset.mem_filter.mp hn).2.1
  apply ite_eq_right
  intro h
  have hdn : p ∣ n := by
    rw [← Nat.sub_sub_self hlt.le]
    exact Nat.dvd_sub hN (hd.trans h)
  have hg := Nat.dvd_gcd hdn hN
  rw [hcop.gcd_eq_one] at hg
  exact hp.not_dvd_one hg

/-- The first-power compensation recovers every divisor of N in the
outer prime range; the square progression at the same prime also vanishes. -/
theorem outer_prime_divisor_zero {N p : ℕ} (hp : p.Prime) (hN : p ∣ N) :
    siftedProgression N p = 0 ∧ siftedProgression N (p*p) = 0 :=
  ⟨progression_zero_of_prime_divides hp hN (dvd_refl p),
   progression_zero_of_prime_divides hp hN (dvd_mul_right p p)⟩

theorem square_progression_support (N : ℕ) (S : Finset ℕ) :
    (∑ q ∈ S, siftedProgression N (q*q)) =
      ∑ q ∈ S.filter (fun q => q*q ≤ N), siftedProgression N (q*q) := by
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro q _
  by_cases h : q*q ≤ N
  · simp [h]
  · simp [h,progression_zero_of_large_modulus (lt_of_not_ge h)]

theorem sqrt_cast_bound (N : ℕ) : (N.sqrt : ℝ) ≤ Real.sqrt N := by
  apply Real.le_sqrt_of_sq_le
  rw [pow_two]
  exact_mod_cast (Nat.le_sqrt.mp (le_refl N.sqrt))

theorem square_indices_card_le (N : ℕ) (S : Finset ℕ) (hS : ∀ q ∈ S, 0 < q) :
    ((S.filter (fun q => q*q ≤ N)).card : ℝ) ≤ Real.sqrt N := by
  have hs : S.filter (fun q => q*q ≤ N) ⊆ Finset.Icc 1 N.sqrt := by
    intro q hq
    obtain ⟨hmem,hsq⟩ := Finset.mem_filter.mp hq
    exact Finset.mem_Icc.mpr ⟨hS q hmem,Nat.le_sqrt.mpr hsq⟩
  have hc := Finset.card_le_card hs
  simp only [Nat.card_Icc, Nat.add_sub_cancel] at hc
  exact le_trans (by exact_mod_cast hc) (sqrt_cast_bound N)

/-- Summation of actual sampled square progressions over an arbitrary
finite set of odd indices past y, including one 1/4 endpoint per index
in the effective support. -/
theorem sampled_square_tail {N : ℕ} (hN : 0 < N) (he : Even N)
    (S : Finset ℕ) {y : ℝ} (hy : 1 < y)
    (hS : ∀ q ∈ S, Odd q ∧ y < (q : ℝ)) :
    (∑ q ∈ S, siftedProgression N (q*q)) ≤
      Real.log N * ((N : ℝ)/(12*(y-1)) + Real.sqrt N/4) := by
  let T := S.filter (fun q => q*q ≤ N)
  have hpos := Real.log_nonneg (show (1 : ℝ) ≤ N by exact_mod_cast hN)
  have hq (q : ℕ) (hq : q ∈ T) := hS q (Finset.mem_filter.mp hq).1
  have hcard : (T.card : ℝ) ≤ Real.sqrt N := square_indices_card_le N S (fun q h => by
    have := (hS q h).2
    exact_mod_cast (show (0 : ℝ) < q by linarith))
  have hterm (q : ℕ) (hqT : q ∈ T) : siftedProgression N (q*q) ≤
      Real.log N * (((N : ℝ)/12)*(1/(q : ℝ)^2) + 1/4) := by
    convert siftedProgression_odd_multiples_bound (d := q*q) hN he ((hq q hqT).1.mul (hq q hqT).1) using 1
    push_cast
    ring
  rw [square_progression_support]
  calc
    _ ≤ ∑ q ∈ T, Real.log N * (((N : ℝ)/12)*(1/(q : ℝ)^2)+1/4) := Finset.sum_le_sum hterm
    _ = Real.log N * (((N : ℝ)/12)*(∑ q ∈ T, 1/(q : ℝ)^2) + (T.card : ℝ)/4) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
      simp [div_eq_mul_inv]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hpos
      have h := mul_le_mul_of_nonneg_left (reciprocal_square_tail T hy (fun q h => (hq q h).2))
        (show 0 ≤ (N : ℝ)/12 by positivity)
      calc
        _ ≤ (N : ℝ)/12 * (1/(y-1)) + Real.sqrt N/4 := add_le_add h (by linarith)
        _ = _ := by rw [div_eq_mul_inv (N : ℝ) (12*(y-1)), mul_inv_rev]; ring

end
end ChenSections.LowerOrdinaryProof
