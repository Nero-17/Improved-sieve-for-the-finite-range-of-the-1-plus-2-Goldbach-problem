import ChenSections.LowerOrdinaryProofUpperCharacters
import ChenSections.LowerOrdinaryProofPruning

/-! The literal upper sieve as a mixed Fourier sum on each input. -/

namespace ChenSections.LowerOrdinaryProof

open SquarefreeCharacters PrimitiveCharacters
open scoped BigOperators Classical
noncomputable section

def avoidResidues (T : Finset ℕ) (a b : ℤ) : ℂ :=
  if ∀ p ∈ T, ¬(p : ℤ) ∣ b-a then 1 else 0

theorem quadratic_residue_upper (T : Finset ℕ) (a b : ℤ) :
    (avoidResidues T a b).re ≤ (quadraticUpper T (residueIndicator a b)).re := by
  let factors := T.filter (fun p : ℕ => (p : ℤ) ∣ b-a)
  have hcount : (∑ p ∈ T, residueIndicator a b p) = (factors.card : ℂ) := by
    unfold residueIndicator
    rw [← Finset.sum_filter]
    simp [factors]
  have hpow (p : ℕ) : (residueIndicator a b p)^2 = residueIndicator a b p := by
    unfold residueIndicator
    split <;> norm_num
  have heq : quadraticUpper T (residueIndicator a b) =
      ((1 - (factors.card : ℝ) + ((factors.card : ℝ)^2 - factors.card)/2 : ℝ) : ℂ) := by
    simp [quadraticUpper,hpow,hcount]
  rw [heq,Complex.ofReal_re]
  have hzero : factors.card = 0 ↔ ∀ p ∈ T, ¬(p : ℤ) ∣ b-a := by
    rw [Finset.card_eq_zero]
    exact Finset.filter_eq_empty_iff
  by_cases hz : factors.card = 0
  · rw [avoidResidues,ite_eq_left (hzero.mp hz),hz]
    norm_num
  · rw [avoidResidues,ite_eq_right (mt hzero.mpr hz),Complex.zero_re]
    by_cases hone : factors.card = 1
    · norm_num [hone]
    · have hc : (2 : ℝ) ≤ factors.card := by exact_mod_cast (show 2 ≤ factors.card by omega)
      nlinarith [mul_nonneg (sub_nonneg.mpr hc)
        (show (0 : ℝ) ≤ (factors.card : ℝ)-1 by linarith)]

def transformedHead (v : ℕ) (H E : Finset ℕ) (a b : ℤ) : ℂ :=
  ∑ S ∈ H.powerset, lowerConductorWeight H S * mixedConductorKernel v (S ∪ E) a b

def upperKernel (v : ℕ) (H T : Finset ℕ) (a b : ℤ) : ℂ :=
  residueIndicator a b v * avoidResidues H a b * quadraticUpper T (residueIndicator a b)

/-- At each input coprime to the level, the quadratic bound consists
of the exact mixed character projectors, with the head and tail indexed
by their actual distinct prime factors. -/
theorem upper_kernel_expansion {v : ℕ} [NeZero v] (H T : Finset ℕ) (a b : ℤ)
    (hd : Disjoint H T) (hpr : ∀ p ∈ H ∪ T, Nat.Prime p)
    (hv : v.Coprime (∏ p ∈ H ∪ T, p))
    (ha : IsCoprime a ((v * (∏ p ∈ H ∪ T, p) : ℕ) : ℤ))
    (hb : IsCoprime b ((v * (∏ p ∈ H ∪ T, p) : ℕ) : ℤ)) :
    upperKernel v H T a b =
      quadraticUpper T primeDensity * transformedHead v H ∅ a b +
      (∑ p ∈ T, ((∑ r ∈ T, primeDensity r)-primeDensity p-1)*transformedHead v H {p} a b) +
      (∑ p ∈ T, ∑ q ∈ T.erase p, transformedHead v H {p,q} a b)/2 := by
  let head := residueIndicator a b v * avoidResidues H a b
  let perturbation := fun p => residueIndicator a b p - primeDensity p
  have hkernel (E : Finset ℕ) (hE : E ⊆ T) :
      head * (∏ p ∈ E, perturbation p) = transformedHead v H E a b := by
    have hs : H ∪ E ⊆ H ∪ T := Finset.union_subset_union_right hE
    have hcop (x : ℤ) (hx : IsCoprime x ((v * (∏ p ∈ H ∪ T, p) : ℕ) : ℤ)) :
        IsCoprime x ((v * (∏ p ∈ H ∪ E, p) : ℕ) : ℤ) := by
      rw [Nat.cast_mul] at hx ⊢
      apply IsCoprime.mul_right hx.of_mul_right_left
      have hi := hx.of_mul_right_right
      rw [← Finset.prod_sdiff (f := fun p : ℕ => p) hs,Nat.cast_mul] at hi
      exact hi.of_mul_right_right
    exact head_with_tail_conductor H E a b (hd.mono_right hE) (fun p hp => hpr p (hs hp))
      (Nat.coprime_prod_right_iff.mpr (fun p hp => Nat.coprime_prod_right_iff.mp hv p (hs hp)))
      (hcop a ha) (hcop b hb)
  have htriv : head = transformedHead v H ∅ a b := by simpa using hkernel ∅ (Finset.empty_subset T)
  have hsingle (p : ℕ) (hp : p ∈ T) : head * perturbation p = transformedHead v H {p} a b := by
    simpa using hkernel {p} (Finset.singleton_subset_iff.mpr hp)
  have hpair (p q : ℕ) (hp : p ∈ T) (hq : q ∈ T.erase p) :
      head * (perturbation p * perturbation q) = transformedHead v H {p,q} a b := by
    have hd' := Finset.mem_erase.mp hq
    have hs : ({p,q} : Finset ℕ) ⊆ T :=
      Finset.insert_subset_iff.mpr ⟨hp,Finset.singleton_subset_iff.mpr hd'.2⟩
    simpa [Finset.prod_insert,Ne.symm hd'.1] using hkernel {p,q} hs
  change head * quadraticUpper T (residueIndicator a b) = _
  rw [actual_upper_centered]
  rw [mul_add, mul_add, Finset.mul_sum, mul_div_assoc', Finset.mul_sum]
  refine congrArg₂ (·+·) (congrArg₂ (·+·) ?_ ?_) (congrArg (·/2) ?_)
  · rw [mul_comm,htriv]
  · apply Finset.sum_congr rfl
    intro p hp
    change head * (_ * perturbation p) = _
    rw [mul_left_comm,hsingle p hp]
  · apply Finset.sum_congr rfl
    intro p hp
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun q hq => hpair p q hp hq)

def outerInputs (N v : ℕ) : Finset ℕ := (prunedInputs N).filter (fun n => n.Coprime v)

private theorem coprime_of_congruent {N n v : ℕ} (hn : n ≤ N) (h : v ∣ N-n)
    (hN : N.Coprime v) : n.Coprime v := by
  apply Nat.eq_one_of_dvd_one
  rw [← hN.gcd_eq_one]
  apply Nat.dvd_gcd _ (Nat.gcd_dvd_right ..)
  conv_rhs => rw [← Nat.sub_add_cancel hn]
  exact dvd_add ((Nat.gcd_dvd_right n v).trans h) (Nat.gcd_dvd_left n v)

private theorem int_diff_iff {N n d : ℕ} (hn : n ≤ N) :
    (d : ℤ) ∣ (n : ℤ)-N ↔ d ∣ N-n := by
  rw [← dvd_neg,neg_sub,← Nat.cast_sub hn]
  exact Int.natCast_dvd_natCast

/-- Actual sifted charge at v, bounded by the Bonferroni polynomial on
inputs coprime to the outer conductor, with the certified cost of restoring
the removed prime chains. -/
theorem progression_le_upper_kernel {N v : ℕ} (hN : 0 < N) (hv : N.Coprime v)
    (H T : Finset ℕ) (hH : H ⊆ LowerOrdinary.firstCellSievePrimes N)
    (hT : T ⊆ LowerOrdinary.firstCellSievePrimes N) :
    siftedProgression N v ≤ (∑ n ∈ outerInputs N v,
      mangoldtWeight N n * (upperKernel v H T N n).re) + 15 * (Real.log N / 4) := by
  let terms := ((rawSurvivors N).filter (fun n => ∀ p ∈ LowerOrdinary.firstCellSievePrimes N, ¬p ∣ n)).filter
    (fun n => v ∣ N-n)
  have hsubset : terms ⊆ outerInputs N v := by
    intro n hn
    obtain ⟨hr,hdiv⟩ := Finset.mem_filter.mp hn
    obtain ⟨hraw,hpruned⟩ := Finset.mem_filter.mp hr
    have hm := Finset.mem_filter.mp hraw
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hm.1,hm.2.1,hpruned⟩,
      coprime_of_congruent (Finset.mem_range.mp hm.1).le hdiv hv⟩
  have heq : (outerInputs N v).filter (fun n => n ∈ terms) = terms := by
    ext n
    simp only [Finset.mem_filter,and_iff_right_iff_imp]
    exact fun h => hsubset h
  have bound := restore_ordinary_progression hN v
  rw [← Finset.sum_filter] at bound
  apply bound.trans
  refine add_le_add ?_ le_rfl
  change (∑ n ∈ terms, mangoldtWeight N n) ≤ _
  rw [← heq,Finset.sum_filter]
  apply Finset.sum_le_sum
  intro n hn
  have hpruned := Finset.mem_filter.mp (Finset.mem_filter.mp hn).1
  have hlt := Finset.mem_range.mp hpruned.1
  have hweight := mangoldtWeight_nonneg hlt
  have hq := quadratic_residue_upper T (N : ℤ) n
  by_cases ht : n ∈ terms
  · have hcong := (Finset.mem_filter.mp ht).2
    have hr := (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).1
    have hp := ((mem_rawSurvivors_iff N n hlt).mp hr).2
    have hH' : ∀ p ∈ H, ¬(p : ℤ) ∣ (n : ℤ)-N := fun p h hdiv =>
      hp p (hH h) ((int_diff_iff hlt.le).mp hdiv)
    have hT' : ∀ p ∈ T, ¬(p : ℤ) ∣ (n : ℤ)-N := fun p h hdiv =>
      hp p (hT h) ((int_diff_iff hlt.le).mp hdiv)
    simp only [avoidResidues,ite_eq_left hT',Complex.one_re] at hq
    simp only [ite_eq_left ht, upperKernel,residueIndicator,avoidResidues,ite_eq_left hH',
      ite_eq_left ((int_diff_iff hlt.le).mpr hcong),one_mul]
    exact le_mul_of_one_le_right hweight hq
  · rw [ite_eq_right ht]
    apply mul_nonneg hweight
    have hzero : 0 ≤ (avoidResidues T (N : ℤ) n).re := by
      unfold avoidResidues
      split <;> simp
    unfold upperKernel residueIndicator avoidResidues
    split <;> split <;> simp only [one_mul,zero_mul,mul_zero,Complex.zero_re,le_refl]
    exact hzero.trans hq

end
end ChenSections.LowerOrdinaryProof
