import ChenSections.LowerOrdinaryProofMixedBound
import ChenSections.LowerOrdinaryProofOuterPruning

/-! The ordinary upper progression from the complete quadratic explicit
formula, averaged over all characters of the outer prime-power level. -/

namespace ChenSections.LowerOrdinaryProof

open SquarefreeCharacters PrimitiveCharacters
open scoped BigOperators Classical
noncomputable section

def outerZeroBase (q j : ℕ) : ℝ :=
  (50/193)*j*Real.log q - 0.29 + 0.61/(q^j).totient

def fullOuterCharacterEstimate (N q j : ℕ) (H T : Finset ℕ) : Prop :=
  ∀ E ⊆ T, ∀ S ∈ H.powerset, ∀ χ ∈ primitiveFamily (∏ p ∈ S ∪ E, p),
    (∑ ξ : DirichletCharacter ℂ (q^j),
      let η := glue (q^j) (∏ p ∈ S ∪ E, p) (ξ,χ)
      ‖fullColumn N η.conductor η.primitiveCharacter - (if η=1 then (N : ℂ)/6 else 0)‖) ≤
        ((q^j).totient : ℝ)*(Real.sqrt N*(outerZeroBase q j +
          (50/193)*Real.log ((∏ p ∈ S ∪ E, p : ℕ) : ℝ)) + 2)

theorem upper_from_full_quadratic {N q j : ℕ} (hN : 0 < N)
    (hlo : 42.83 ≤ Real.log (N : ℝ)) (hhi : Real.log (N : ℝ) ≤ 43)
    (hq : q.Prime) (hj : 0 < j) (hNv : N.Coprime (q^j))
    (H T : Finset ℕ) (hH : H ⊆ LowerOrdinary.firstCellSievePrimes N)
    (hT : T ⊆ LowerOrdinary.firstCellSievePrimes N) (hd : Disjoint H T)
    (hv : (q^j).Coprime (∏ p ∈ H ∪ T, p))
    (hfull : fullOuterCharacterEstimate N q j H T) :
    siftedProgression N (q^j) ≤
      (quadraticUpper T primeDensity * (((N : ℂ)/6)/((q^j).totient : ℂ)*∏ p ∈ H, (1-primeDensity p))).re +
        upperAbsolute T (fun E =>
          ((∏ p ∈ H, (1-1/((p : ℝ)-1))) * ∏ p ∈ E, (1-1/((p : ℝ)-1))) *
            Real.sqrt N * (2 : ℝ)^H.card * (outerZeroBase q j+0.00001 +
              (50/193)*(Real.log ((∏ p ∈ E, p : ℕ) : ℝ)+(∑ p ∈ H, Real.log (p : ℝ))/2))) +
        15*(Real.log N/4) := by
  let : NeZero (q^j) := ⟨pow_ne_zero _ hq.ne_zero⟩
  have hp (p : ℕ) (h : p ∈ H ∪ T) : Nat.Prime p ∧ 2 < p := by
    obtain ⟨hprime,h₃,_⟩ := LowerOrdinary.mem_firstCellSievePrimes.mp (Finset.union_subset hH hT h)
    exact ⟨hprime,h₃⟩
  apply (progression_mixed_bound hN hNv H T hH hT hd hv).trans
  refine add_le_add (add_le_add le_rfl (upper_absolute_mono T _ _ ?_)) le_rfl
  intro E hE
  have h₁ : H ∪ E ⊆ H ∪ T := Finset.union_subset_union_right hE
  apply centered_head_log_bound N H E (hd.mono_right hE) (fun p h => hp p (h₁ h))
    (Nat.coprime_prod_right_iff.mpr (fun p h => Nat.coprime_prod_right_iff.mp hv p (h₁ h)))
    (outerZeroBase q j+0.00001)
  intro S hS χ hχ
  have hs := Finset.mem_powerset.mp hS
  have hse : S ∪ E ⊆ H ∪ T := Finset.union_subset_union hs hE
  have hpr (p : ℕ) (h : p ∈ S ∪ E) := (hp p (hse h)).1
  have hsmall : S ∪ E ⊆ LowerOrdinary.firstCellSievePrimes N := hse.trans (Finset.union_subset hH hT)
  let u := ∏ p ∈ S ∪ E, p
  let : NeZero ((q^j)*u) := ⟨mul_ne_zero (pow_ne_zero _ hq.ne_zero) (squarefree_prime_product _ hpr).ne_zero⟩
  have hNm : N.Coprime ((q^j)*u) := Nat.coprime_mul_iff_right.mpr ⟨hNv,Nat.coprime_prod_right_iff.mpr
    (fun p h => ((hpr p h).coprime_iff_not_dvd.mpr (LowerOrdinary.mem_firstCellSievePrimes.mp (hsmall h)).2.2.2).symm)⟩
  have hin (n : ℕ) (hn : n ∈ outerInputs N (q^j)) : n.Coprime ((q^j)*u) := by
    obtain ⟨hpruned,hnv⟩ := Finset.mem_filter.mp hn
    exact Nat.coprime_mul_iff_right.mpr ⟨hnv,Nat.coprime_prod_right_iff.mpr
      (fun p h => ((hpr p h).coprime_iff_not_dvd.mpr ((Finset.mem_filter.mp hpruned).2.2 p (hsmall h))).symm)⟩
  have h := averaged_primitive_transfer hN hlo hhi hq hj hNm hin (fun ξ => glue (q^j) u (ξ,χ))
    (outerZeroBase q j+(50/193)*Real.log u) (hfull E hE S hS χ hχ)
  apply h.trans_eq
  ring

end
end ChenSections.LowerOrdinaryProof
