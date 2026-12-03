import ChenSections.LowerRowProofEulerParity
import ChenSections.LowerOrdinaryProofFullUpper

namespace ChenSections.LowerRowProof

open DirichletCharacter ChenSections.SquarefreeCharacters ChenSections.PrimitiveCharacters
open ChenSections.LowerOrdinaryProof
open scoped BigOperators Classical
noncomputable section

local instance {m : ℕ} [NeZero m] (χ : DirichletCharacter ℂ m) :
    NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩

/-- The individual primitive explicit-formula inequality before any averaging in the outer level. -/
def primitiveHadamardColumnBound (N f : ℕ) [NeZero f] (ψ : DirichletCharacter ℂ f) : Prop :=
  ‖fullColumn N f ψ - (if f = 1 then (N : ℂ)/6 else 0)‖ ≤
    Real.sqrt N * ((Real.log f / 2 + outerArchimedeanTerm ψ + (logDeriv ψ.LFunction 2.43).re +
      (if f = 1 then 1/(2.43 : ℝ) + 1/(2.43-1) else 0)) / 1.93) + 2

/-- The absolute zero sum in the quadratic explicit formula is bounded directly by the
real Hadamard sum on the critical line. -/
theorem primitiveHadamardColumnBound_of_formulas {N f : ℕ} [NeZero f]
    (ψ : DirichletCharacter ℂ f) {ι : Type*} (zeros : ι → ℂ)
    (critical : ∀ i, (zeros i).re = 1/2)
    (hhadamard : HasSum (fun i => (100/193 : ℝ)*((((243/100 : ℝ) : ℂ)-zeros i)⁻¹).re)
      ((Real.log f / 2 + outerArchimedeanTerm ψ + (logDeriv ψ.LFunction 2.43).re +
        (if f = 1 then 1/(2.43 : ℝ) + 1/(2.43-1) else 0)) / 1.93))
    (hformula : ‖fullColumn N f ψ - (if f = 1 then (N : ℂ)/6 else 0)‖ ≤
      Real.sqrt N * (∑' i, 1 / ‖(zeros i+1)*(zeros i+2)‖) + 2) :
    primitiveHadamardColumnBound N f ψ := by
  have hle := fun i => SharedAnalysis.complexMellinPoissonComparison (critical i)
  have hs := Summable.of_nonneg_of_le (fun i => by positivity) hle hhadamard.summable
  exact hformula.trans (add_le_add_left (mul_le_mul_of_nonneg_left
    ((hs.tsum_le_tsum hle hhadamard.summable).trans_eq hhadamard.tsum_eq) (Real.sqrt_nonneg _)) _)

/-- The conductor of each primitive representative divides the full level. -/
theorem outer_log_conductor {q j u : ℕ} [NeZero q] [NeZero u] (χ : DirichletCharacter ℂ u)
    (ξ : DirichletCharacter ℂ (q^j)) :
    Real.log (glue (q^j) u (ξ,χ)).conductor ≤ j * Real.log q + Real.log u := by
  let η := glue (q^j) u (ξ,χ)
  have hc : η.conductor ≤ q^j*u := Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne _)) η.conductor_dvd_level
  have h := Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero η.conductor_ne_zero))
    (show (η.conductor : ℝ) ≤ ((q^j*u : ℕ) : ℝ) by exact_mod_cast hc)
  simpa [η,Nat.cast_mul,Nat.cast_pow,Real.log_mul (pow_ne_zero _
    (Nat.cast_ne_zero.mpr (NeZero.ne q))) (Nat.cast_ne_zero.mpr (NeZero.ne u)), Real.log_pow] using h

/-- At most one term in the full outer family incurs the pole cost. -/
theorem outer_pole_sum {v u : ℕ} [NeZero v] [NeZero u] (hc : v.Coprime u)
    (χ : DirichletCharacter ℂ u) (P : ℝ) (hP : 0 ≤ P) :
    (∑ ξ : DirichletCharacter ℂ v, if glue v u (ξ,χ) = 1 then P else 0) ≤ P := by
  calc
    _ ≤ ∑ ξ : DirichletCharacter ℂ v, if ξ = 1 then P else 0 := by
      apply Finset.sum_le_sum
      intro ξ _
      by_cases he : glue v u (ξ,χ) = 1
      · have hξχ := (glue_bijective hc).injective (he.trans (map_one (glue v u)).symm)
        have hξ : ξ = 1 := congrArg Prod.fst hξχ
        rw [ite_eq_left he, ite_eq_left hξ]
      · rw [ite_eq_right he]; split <;> simp [hP]
    _ = _ := by simp

/-- The mean before applying the common quadratic explicit formula. -/
theorem outer_column_bound_of_cases {N q j u : ℕ} [NeZero q] [NeZero u]
    (hq : q.Prime) (hq59 : 59 ≤ q) (hj : 0 < j) (hc : (q^j).Coprime u)
    (χ : DirichletCharacter ℂ u) (hχ : χ.IsPrimitive)
    (hcolumn : ∀ ξ : DirichletCharacter ℂ (q^j),
      let η := glue (q^j) u (ξ,χ)
      primitiveHadamardColumnBound N η.conductor η.primitiveCharacter ∨
      ‖fullColumn N η.conductor η.primitiveCharacter - (if η=1 then (N : ℂ)/6 else 0)‖ ≤
        Real.sqrt N * (((j*Real.log q + Real.log u)/2 + (outerArchimedeanTerm η.primitiveCharacter +
          (logDeriv η.primitiveCharacter.LFunction 2.43).re) +
          (if η=1 then 1/2.43 + 1/(2.43-1) else 0))/1.93) + 2) :
    (∑ ξ : DirichletCharacter ℂ (q^j),
      let η := glue (q^j) u (ξ,χ)
      ‖fullColumn N η.conductor η.primitiveCharacter - (if η = 1 then (N : ℂ)/6 else 0)‖) ≤
      ((q^j).totient : ℝ) * (Real.sqrt N * (outerZeroBase q j + (50/193)*Real.log u) + 2) := by
  let η (ξ : DirichletCharacter ℂ (q^j)) := glue (q^j) u (ξ,χ)
  let A (ξ : DirichletCharacter ℂ (q^j)) := outerArchimedeanTerm (η ξ).primitiveCharacter +
    (logDeriv (η ξ).primitiveCharacter.LFunction 2.43).re
  let P (ξ : DirichletCharacter ℂ (q^j)) : ℝ := if η ξ = 1 then 1/2.43 + 1/(2.43-1) else 0
  let φ : ℝ := (q^j).totient
  have hφ : 0 < φ := Nat.cast_pos.mpr (Nat.totient_pos.mpr (pow_pos hq.pos _))
  have hcard : (Fintype.card (DirichletCharacter ℂ (q^j)) : ℝ) = φ := by
    simp [φ, ← Nat.card_eq_fintype_card, card_eq_totient_of_hasEnoughRootsOfUnity]
  have hA : (∑ ξ, A ξ) ≤ (-0.29 * 1.93) * φ := by
    exact (div_le_iff₀ hφ).mp ((div_le_iff₀ (by norm_num : (0 : ℝ) < 1.93)).mp
      (outer_primitive_arch_euler_average hq hq59 hj hc χ hχ))
  have hP : (∑ ξ, P ξ) ≤ 1/2.43 + 1/(2.43-1) := outer_pole_sum hc χ _ (by norm_num)
  have hper (ξ : DirichletCharacter ℂ (q^j)) :
      ‖fullColumn N (η ξ).conductor (η ξ).primitiveCharacter -
          (if η ξ = 1 then (N : ℂ)/6 else 0)‖ ≤
      Real.sqrt N * (((j*Real.log q+Real.log u)/2 + A ξ + P ξ)/1.93) + 2 := by
    have heq := (η ξ).eq_one_iff_conductor_eq_one
    rcases hcolumn ξ with h|h
    swap
    · exact h
    change primitiveHadamardColumnBound N (η ξ).conductor (η ξ).primitiveCharacter at h
    unfold primitiveHadamardColumnBound at h
    simp only [← heq] at h
    apply h.trans
    unfold A P
    apply add_le_add_left
    apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
    apply div_le_div_of_nonneg_right _ (by norm_num)
    have hlog : Real.log (η ξ).conductor ≤ j*Real.log q+Real.log u := outer_log_conductor χ ξ
    linarith only [hlog]
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun ξ _ => hper ξ)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, hcard] at hsum
  apply hsum.trans
  calc
    _ ≤ Real.sqrt N * ((φ*((j*Real.log q+Real.log u)/2) + (-0.29 * 1.93)*φ +
          (1/2.43 + 1/(2.43-1)))/1.93) + φ*2 := by gcongr; ring_nf; rfl
    _ ≤ _ := by
      change _ ≤ φ*(Real.sqrt N * ((50/193)*j*Real.log q - 0.29 + 0.61/φ +
        (50/193)*Real.log u) + 2)
      field_simp [hφ.ne']
      nlinarith [mul_nonneg hφ.le (Real.sqrt_nonneg (N : ℝ))]

theorem outer_column_bound_from_individual {N q j u : ℕ} [NeZero q] [NeZero u]
    (hq : q.Prime) (hq59 : 59 ≤ q) (hj : 0 < j) (hc : (q^j).Coprime u)
    (χ : DirichletCharacter ℂ u) (hχ : χ.IsPrimitive)
    (hcolumn : ∀ ξ : DirichletCharacter ℂ (q^j),
      let η := glue (q^j) u (ξ,χ)
      primitiveHadamardColumnBound N η.conductor η.primitiveCharacter) :
    (∑ ξ : DirichletCharacter ℂ (q^j),
      let η := glue (q^j) u (ξ,χ)
      ‖fullColumn N η.conductor η.primitiveCharacter - (if η = 1 then (N : ℂ)/6 else 0)‖) ≤
      ((q^j).totient : ℝ) * (Real.sqrt N * (outerZeroBase q j + (50/193)*Real.log u) + 2) :=
  outer_column_bound_of_cases hq hq59 hj hc χ hχ (fun ξ => Or.inl (hcolumn ξ))

/-- The actual condition consumed by the ordinary upper sieve now only needs the individual
primitive explicit formula at the divisors of its full level. -/
theorem fullOuterCharacterEstimate_of_individual {N q j : ℕ} [NeZero q]
    (hq : q.Prime) (hq59 : 59 ≤ q) (hj : 0 < j) (H T : Finset ℕ)
    (hprime : ∀ p ∈ H ∪ T, p.Prime) (hc : (q^j).Coprime (∏ p ∈ H ∪ T, p))
    (hcolumn : ∀ (f : ℕ) [NeZero f], f ∣ q^j*(∏ p ∈ H ∪ T, p) →
      ∀ ψ : DirichletCharacter ℂ f, ψ.IsPrimitive → primitiveHadamardColumnBound N f ψ) :
    fullOuterCharacterEstimate N q j H T := by
  intro E hE S hS χ hχ
  have hs := Finset.mem_powerset.mp hS
  have hsub := Finset.union_subset_union hs hE
  let u := ∏ p ∈ S ∪ E, p
  let : NeZero u := ⟨(squarefree_prime_product _ (fun p hp => hprime p (hsub hp))).ne_zero⟩
  have hd : u ∣ ∏ p ∈ H ∪ T, p := Finset.prod_dvd_prod_of_subset _ _ _ hsub
  apply outer_column_bound_from_individual hq hq59 hj (hc.of_dvd_right hd) χ
    (by simpa [primitiveFamily] using hχ)
  intro ξ
  let η := glue (q^j) u (ξ,χ)
  exact hcolumn η.conductor (η.conductor_dvd_level.trans (Nat.mul_dvd_mul_left _ hd))
    η.primitiveCharacter η.primitiveCharacter_isPrimitive

end
end ChenSections.LowerRowProof
