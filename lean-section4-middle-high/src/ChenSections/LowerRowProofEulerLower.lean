import ChenSections.LowerRowProofEulerAssembly
import ChenSections.LowerRowProofEulerIndividual

namespace ChenSections.LowerRowProof

open LowerOrdinaryProof PrimitiveCharacters SquarefreeCharacters Manuscript
open scoped BigOperators Classical
noncomputable section

/-- The individual version of the ordinary bound, before taking absolute sieve coefficients. -/
theorem ordinary_lower_column_of_individual {N f : ℕ} [NeZero f]
    (χ : DirichletCharacter ℂ f) (h : primitiveHadamardColumnBound N f χ) :
    ‖fullColumn N f χ - (if f = 1 then (N : ℂ)/6 else 0)‖ ≤
      Real.sqrt N * ((50/193)*Real.log f - 1/16 + (if f = 1 then 0.6 else 0)) + 2 := by
  let κ : ℕ := if χ.Even then 0 else 1
  have hκ : κ ≤ 1 := by dsimp [κ]; split <;> decide
  have ha : outerArchimedeanTerm χ ≤ -(448/1000 : ℝ) := by
    have hγ := (GammaEstimate.archimedean_243 κ hκ).le
    change ((Complex.digamma ((((2.43 : ℝ)+κ)/2 : ℝ) : ℂ)).re - Real.log Real.pi)/2 ≤ _
    convert hγ using 1
    norm_num
  have he := individual_logDeriv_real_le χ
  apply h.trans
  apply add_le_add_left
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  have hscalar (a e l : ℝ) (P : Prop) [Decidable P] (ha' : a ≤ -(448/1000))
      (he' : e ≤ 0.324) :
      (l/2+a+e+(if P then 1/(2.43:ℝ)+1/(2.43-1) else 0))/1.93 ≤
        (50/193)*l-1/16+(if P then 0.6 else 0) := by
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 1.93)).mpr
    by_cases hP : P <;> norm_num [hP] at ha' he' ⊢ <;> linarith only [ha',he']
  exact hscalar _ _ _ _ ha he

/-- The lower sieve uses the same individual primitive formula as the ordinary upper sieve. -/
theorem ordinary_lower_sieve_of_individual {N : ℕ} (hN : 0 < N)
    (hlo : 42.83 ≤ Real.log (N : ℝ)) (hhi : Real.log (N : ℝ) ≤ 43)
    (hcolumn : ∀ (f : ℕ) [NeZero f], f ∣ headLevel (LowerOrdinary.firstCellSievePrimes N) →
      ∀ χ : DirichletCharacter ℂ f, χ.IsPrimitive → primitiveHadamardColumnBound N f χ) :
    0.99944 * (((N : ℝ)/6)*lowerProduct N) < siftedProgression N 1 := by
  apply lower_sieve_of_full_quadratic_explicit_formula N hN hlo hhi
  intro S hS χ hχ
  have hsub := Finset.mem_powerset.mp hS
  have hp (p : ℕ) (h : p ∈ S) := (LowerOrdinary.mem_firstCellSievePrimes.mp (hsub h)).1
  let : NeZero (headLevel S) := ⟨(squarefree_prime_product S hp).ne_zero⟩
  have hd : headLevel S ∣ headLevel (LowerOrdinary.firstCellSievePrimes N) :=
    Finset.prod_dvd_prod_of_subset _ _ _ hsub
  have he : headLevel S = 1 ↔ S = ∅ := by
    constructor
    · intro hs
      by_contra hn
      obtain ⟨p,hpS⟩ := Finset.nonempty_iff_ne_empty.mpr hn
      have hdvd : p ∣ headLevel S := Finset.dvd_prod_of_mem id hpS
      exact (hp p hpS).not_dvd_one (hs ▸ hdvd)
    · rintro rfl; simp [headLevel]
  simpa only [he] using ordinary_lower_column_of_individual χ
    (hcolumn _ hd χ (by simpa [primitiveFamily] using hχ))

end
end ChenSections.LowerRowProof
