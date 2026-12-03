import ChenSections.LowerRowProofEulerAssembly
import ChenSections.LowerRowProofEulerIndividual

namespace ChenSections.LowerRowProof

open LowerOrdinaryProof PrimitiveCharacters SquarefreeCharacters DirichletCharacter
open scoped BigOperators Classical
noncomputable section

local instance {m : ℕ} [NeZero m] (χ : DirichletCharacter ℂ m) :
    NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩

private theorem digamma_lower {x : ℝ} (hx : 1 ≤ x) :
    -(0.6 : ℝ) ≤ (Complex.digamma (x : ℂ)).re := by
  have hpos : 0 < x := by linarith
  have he := (Complex.re_le_norm
      (Complex.log (x : ℂ) - Complex.digamma (x : ℂ) - 1/(2*(x : ℂ)))).trans
    (GammaEstimate.digamma_uniform_bound (w := (x : ℂ)) hpos)
  have hcast : (1/(2*(x : ℂ)) : ℂ) = ((1/(2*x) : ℝ) : ℂ) := by push_cast; rfl
  simp only [hcast, Complex.sub_re, Complex.log_re, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hpos, Complex.ofReal_re] at he
  have hinv : 1/(2*x) ≤ (1/2 : ℝ) := by apply one_div_le_one_div_of_le (by norm_num); linarith
  have htail : 1/(12*x^2) ≤ (1/12 : ℝ) := by
    apply one_div_le_one_div_of_le (by norm_num); nlinarith [sq_nonneg (x-1)]
  linarith [Real.log_nonneg hx]

theorem outerArchimedeanTerm_lower {m : ℕ} (ψ : DirichletCharacter ℂ m) :
    -1.4 ≤ outerArchimedeanTerm ψ := by
  have hp := Real.log_le_log Real.pi_pos Real.pi_lt_four.le
  rw [show (4 : ℝ) = 2^2 by norm_num, Real.log_pow] at hp
  have hγ := digamma_lower (x := (2.43 + ((if ψ.Even then 0 else 1 : ℕ) : ℝ))/2)
    (by split <;> norm_num)
  unfold outerArchimedeanTerm
  have hscalar (a p l : ℝ) (ha : -0.6 ≤ a) (hp : p ≤ 2*l) (hl : l ≤ 1) :
      -1.4 ≤ (a-p)/2 := by linarith
  exact hscalar _ _ _ hγ (by simpa using hp) (Real.log_two_lt_d9.le.trans (by norm_num))

private theorem fullColumn_one {m : ℕ} (N : ℕ) (χ : DirichletCharacter ℂ m) (hm : m = 1) :
    fullColumn N m χ = fullColumn N 1 1 := by
  subst m
  rw [Subsingleton.elim χ 1]

/-- A direct estimate for the unique primitive character of conductor 1 is allowed in
place of its separate Hadamard identity. The conductor allowance at the outer level
covers this one exceptional column. -/
theorem fullOuterCharacterEstimate_of_nonprincipal {N q j : ℕ} [NeZero q]
    (hq : q.Prime) (hq59 : 59 ≤ q) (hj : 0 < j) (H T : Finset ℕ)
    (hprime : ∀ p ∈ H ∪ T, p.Prime) (hc : (q^j).Coprime (∏ p ∈ H ∪ T, p))
    (principal : ‖fullColumn N 1 1 - (N : ℂ)/6‖ ≤ 0.3 * Real.sqrt N + 1)
    (hcolumn : ∀ (f : ℕ) [NeZero f], f ≠ 1 → f ∣ q^j*(∏ p ∈ H ∪ T, p) →
      ∀ ψ : DirichletCharacter ℂ f, ψ.IsPrimitive → primitiveHadamardColumnBound N f ψ) :
    fullOuterCharacterEstimate N q j H T := by
  intro E hE S hS χ hχ
  have hsub := Finset.union_subset_union (Finset.mem_powerset.mp hS) hE
  let u := ∏ p ∈ S ∪ E, p
  let : NeZero u := ⟨(squarefree_prime_product _ (fun p hp => hprime p (hsub hp))).ne_zero⟩
  have hd : u ∣ ∏ p ∈ H ∪ T, p := Finset.prod_dvd_prod_of_subset _ _ _ hsub
  apply outer_column_bound_of_cases hq hq59 hj (hc.of_dvd_right hd) χ
    (by simpa [primitiveFamily] using hχ)
  intro ξ
  let η := glue (q^j) u (ξ,χ)
  by_cases h : η.conductor = 1
  · right
    have h₁ := η.eq_one_iff_conductor_eq_one.mpr h
    change ‖fullColumn N η.conductor η.primitiveCharacter - (if η=1 then (N : ℂ)/6 else 0)‖ ≤ _
    have hzero := fullColumn_one N η.primitiveCharacter h
    have harch := outerArchimedeanTerm_lower η.primitiveCharacter
    have hE : -(0.324 : ℝ) ≤ (logDeriv η.primitiveCharacter.LFunction 2.43).re :=
      (neg_le_neg (individual_logDeriv_norm_le η.primitiveCharacter)).trans
        (abs_le.mp (Complex.abs_re_le_norm _)).1
    have hqlo : (32 : ℝ) ≤ q := by exact_mod_cast (by omega : 32 ≤ q)
    have hqlog := Real.log_le_log (by norm_num : (0 : ℝ) < 32) hqlo
    rw [show (32 : ℝ) = 2^5 by norm_num, Real.log_pow] at hqlog
    have hj' : 1 ≤ (j : ℝ) := by exact_mod_cast hj
    have hthree : 3 ≤ Real.log (q : ℝ) := by
      have hr : (0.6 : ℝ) ≤ Real.log 2 := (by norm_num : (0.6 : ℝ) ≤ 0.6931471803).trans Real.log_two_gt_d9.le
      norm_num at hqlog
      linarith only [hr,hqlog]
    have hlogq : 3 ≤ j*Real.log q :=
      hthree.trans
        (le_mul_of_one_le_left (Real.log_nonneg (by linarith : (1 : ℝ) ≤ q)) hj')
    have hlogu := Real.log_nonneg (Nat.one_le_cast.mpr (Nat.pos_of_ne_zero (NeZero.ne u)))
    rw [ite_eq_left h₁, hzero]
    apply principal.trans
    rw [mul_comm (0.3 : ℝ)]
    apply add_le_add _ (by norm_num)
    apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
    change 0.3 ≤ ((j*Real.log q + Real.log u)/2 + (outerArchimedeanTerm η.primitiveCharacter +
      (logDeriv η.primitiveCharacter.LFunction 2.43).re) +
      (if η=1 then 1/2.43 + 1/(2.43-1) else 0))/1.93
    rw [ite_eq_left h₁]
    have hscalar (l d a e : ℝ) (hl : 3 ≤ l) (hd : 0 ≤ d)
        (ha : -1.4 ≤ a) (he : -0.324 ≤ e) :
        0.3 ≤ ((l+d)/2 + (a+e) + (1/2.43 + 1/(2.43-1)))/1.93 := by
      apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 1.93)).2
      norm_num at ha he ⊢
      linarith only [hl,hd,ha,he]
    exact hscalar _ _ _ _ hlogq hlogu harch hE
  · left
    exact hcolumn η.conductor h (η.conductor_dvd_level.trans (Nat.mul_dvd_mul_left _ hd))
      η.primitiveCharacter η.primitiveCharacter_isPrimitive

end
end ChenSections.LowerRowProof
