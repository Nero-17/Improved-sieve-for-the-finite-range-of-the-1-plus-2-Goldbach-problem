import ChenSections.LowerOrdinaryProofUpperKernel

/-! The mixed upper sieve after summing against the actual finite
quadratic Mangoldt sequence. -/

namespace ChenSections.LowerOrdinaryProof

open SquarefreeCharacters PrimitiveCharacters
open scoped BigOperators Classical
noncomputable section

def weightedOuterColumn (N v f : ℕ) (χ : DirichletCharacter ℂ f) : ℂ :=
  star (χ ((N : ℤ) : ZMod f)) * ∑ n ∈ outerInputs N v, (mangoldtWeight N n : ℂ)*χ (n : ZMod f)

def headMoment (N v : ℕ) (H E : Finset ℕ) : ℂ :=
  ∑ S ∈ H.powerset, lowerConductorWeight H S *
    ((∑ χ ∈ (((Finset.univ : Finset (DirichletCharacter ℂ v)) ×ˢ primitiveFamily (∏ p ∈ S ∪ E, p)).image
      (glue v (∏ p ∈ S ∪ E, p))), weightedOuterColumn N v (v * (∏ p ∈ S ∪ E, p)) χ) /
      ((v * (∏ p ∈ S ∪ E, p) : ℕ).totient : ℂ))

theorem integration_of_transformed_head (N v : ℕ) (H E : Finset ℕ) :
    (∑ n ∈ outerInputs N v, (mangoldtWeight N n : ℂ)*transformedHead v H E N n) = headMoment N v H E := by
  unfold transformedHead headMoment mixedConductorKernel
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro S _
  unfold familyInner weightedOuterColumn
  simp_rw [div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro χ _
  simp only [Int.cast_natCast]
  rw [Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  ring

theorem upper_progression_moment {N v : ℕ} [NeZero v] (hN : 0 < N) (hNv : N.Coprime v)
    (H T : Finset ℕ) (hH : H ⊆ LowerOrdinary.firstCellSievePrimes N)
    (hT : T ⊆ LowerOrdinary.firstCellSievePrimes N) (hd : Disjoint H T)
    (hv : v.Coprime (∏ p ∈ H ∪ T, p)) :
    siftedProgression N v ≤
      (quadraticUpper T primeDensity * headMoment N v H ∅ +
        (∑ p ∈ T, ((∑ r ∈ T, primeDensity r)-primeDensity p-1)*headMoment N v H {p}) +
        (∑ p ∈ T, ∑ q ∈ T.erase p, headMoment N v H {p,q})/2).re + 15*(Real.log N/4) := by
  have hsmall : H ∪ T ⊆ LowerOrdinary.firstCellSievePrimes N := Finset.union_subset hH hT
  have hpr (p : ℕ) (hp : p ∈ H ∪ T) := (LowerOrdinary.mem_firstCellSievePrimes.mp (hsmall hp)).1
  have hNc : N.Coprime (v*(∏ p ∈ H ∪ T, p)) := Nat.coprime_mul_iff_right.mpr ⟨hNv,
    Nat.coprime_prod_right_iff.mpr (fun p hp => ((hpr p hp).coprime_iff_not_dvd.mpr
      (LowerOrdinary.mem_firstCellSievePrimes.mp (hsmall hp)).2.2.2).symm)⟩
  have hh (n : ℕ) (hn : n ∈ outerInputs N v) : n.Coprime (v*(∏ p ∈ H ∪ T, p)) := by
    obtain ⟨hpruned,hnv⟩ := Finset.mem_filter.mp hn
    exact Nat.coprime_mul_iff_right.mpr ⟨hnv,Nat.coprime_prod_right_iff.mpr
      (fun p hp => ((hpr p hp).coprime_iff_not_dvd.mpr ((Finset.mem_filter.mp hpruned).2.2 p (hsmall hp))).symm)⟩
  have hsplit := Finset.sum_congr (s₁ := outerInputs N v) rfl (fun n hn =>
    congrArg (fun x : ℂ => (mangoldtWeight N n : ℂ)*x) (upper_kernel_expansion H T N n hd hpr hv
      hNc.isCoprime (hh n hn).isCoprime))
  have hm : (∑ n ∈ outerInputs N v, (mangoldtWeight N n : ℂ) * upperKernel v H T N n) =
      quadraticUpper T primeDensity * headMoment N v H ∅ +
        (∑ p ∈ T, ((∑ r ∈ T, primeDensity r)-primeDensity p-1)*headMoment N v H {p}) +
        (∑ p ∈ T, ∑ q ∈ T.erase p, headMoment N v H {p,q})/2 := by
    rw [hsplit]
    simp only [mul_add,Finset.sum_add_distrib,Finset.mul_sum,mul_div_assoc',← Finset.sum_div]
    congr 2
    · rw [← integration_of_transformed_head,Finset.mul_sum]
      exact Finset.sum_congr rfl (fun n _ => by ring)
    · rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro p _
      rw [← integration_of_transformed_head, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun n _ => by ring)
    · rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro p _
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun q _ => integration_of_transformed_head N v H {p,q})
  apply (progression_le_upper_kernel hN hNv H T hH hT).trans_eq
  rw [← hm,Complex.re_sum]
  simp

end
end ChenSections.LowerOrdinaryProof
