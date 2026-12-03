import ChenSections.UpperBranchWide

namespace ChenSections.UpperBranchCharacterLift
open Finset Real DirichletCharacter UpperProduct UpperErrorProjection UpperErrorLowCharacter

/-- On prime indices a lifted character loses only primes dividing its modulus. -/
theorem primitive_column {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d)
    (s : Finset ℕ) (hprime : ∀ p ∈ s, p.Prime) :
    ‖characterColumn s χ‖ ≤ ‖characterColumn s χ.primitiveCharacter‖ + d.primeFactors.card := by
  classical
  let _ : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have heq : characterColumn s χ =
      characterColumn (s.filter (fun p => p.Coprime d)) χ.primitiveCharacter := by
    unfold characterColumn
    rw [sum_filter]
    apply sum_congr rfl
    intro n _
    by_cases h : n.Coprime d
    · rw [ite_eq_left h]
      calc _ = (changeLevel χ.conductor_dvd_level χ.primitiveCharacter) (n:ZMod d) := by
                  rw [changeLevel_primitiveCharacter]
           _ = _ := by
                  simpa using changeLevel_eq_cast_of_dvd' χ.primitiveCharacter χ.conductor_dvd_level h.isCoprime
    · rw [ite_eq_right h]
      exact χ.map_nonunit (fun hu => h (ZMod.isUnit_iff_coprime _ _ |>.mp hu))
  rw [heq]
  exact drop_nonunits (NeZero.ne d) s hprime χ.primitiveCharacter

theorem three_le_of_nonprincipal {q : ℕ} (hq : 1 < q) (χ : DirichletCharacter ℂ q)
    (hn : χ ≠ 1) : 3 ≤ q := by
  classical
  by_contra! h
  have he : q = 2 := by omega
  subst q
  have hc : (univ : Finset (DirichletCharacter ℂ 2)).card ≤ 1 := by
    rw [card_univ,← Nat.card_eq_fintype_card,card_eq_totient_of_hasEnoughRootsOfUnity]
    decide
  exact hn (card_le_one.mp hc χ (mem_univ _) 1 (mem_univ _))

theorem lifted_at {x E : ℝ} {d : ℕ} (hx : 0<x) (hl : 409.4≤log x) (hd : 1<d)
    (hd2 : (d:ℝ)^2≤x) (χ : DirichletCharacter ℂ d) (hχ : χ ≠ 1)
    (h : ∀ (r : ℕ) [NeZero r], 3≤r → (r:ℝ)^2≤x → ∀ ξ : DirichletCharacter ℂ r,
      ξ.IsPrimitive → ξ≠1 → ‖characterColumn (primesAtMost x) ξ‖ ≤ E*√x*log x) :
    ‖characterColumn (primesAtMost x) χ‖ ≤ (E+0.1)*√x*log x := by
  let _ : NeZero d := ⟨by omega⟩
  let _ : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have hc1 : 1 < χ.conductor := by
    have hne := χ.eq_one_iff_conductor_eq_one.not.mp hχ
    have hn := χ.conductor_ne_zero
    omega
  have hcle : χ.conductor ≤ d := Nat.le_of_dvd (by omega) χ.conductor_dvd_level
  have hpr : χ.primitiveCharacter ≠ 1 := by
    intro he
    have hc := χ.primitiveCharacter_isPrimitive
    change χ.primitiveCharacter.conductor = χ.conductor at hc
    rw [he,conductor_one] at hc
    omega
  have hp := h χ.conductor (three_le_of_nonprincipal hc1 _ hpr)
    ((pow_le_pow_left₀ (by positivity) (by exact_mod_cast hcle) 2).trans hd2)
    χ.primitiveCharacter χ.primitiveCharacter_isPrimitive hpr
  have hp' := primitive_column χ (primesAtMost x) (fun p hp => (mem_filter.mp hp).2)
  have hlog : 2*log d ≤ log x := by
    have hh := log_le_log (by positivity : 0 < (d:ℝ)^2) hd2
    simpa only [log_pow,Nat.cast_ofNat] using hh
  have hs : 10 ≤ √x := by
    rw [sqrt_eq_rpow,rpow_def_of_pos hx]
    linarith [Real.add_one_le_exp (log x*(1/2))]
  have hcost : (d.primeFactors.card:ℝ) ≤ 0.1*√x*log x := by
    have he := mul_le_mul_of_nonneg_right hs (show 0 ≤ log x by linarith)
    linarith only [he,hlog,primeFactors_card_le d (NeZero.ne d)]
  calc _ ≤ E*√x*log x + 0.1*√x*log x := hp'.trans (add_le_add hp hcost)
       _ = _ := by ring

/-- The two analytic estimates need only be proved for primitive
nonprincipal characters. The margin 0.1 absorbs deleted prime divisors. -/
theorem nonprincipal_of_primitive
    (h : ∀ (x : ℝ) (r : ℕ) [NeZero r], 0<x → 409.4≤log x → 3≤r → (r:ℝ)^2≤x →
      ∀ χ : DirichletCharacter ℂ r, χ.IsPrimitive → χ≠1 →
        ‖characterColumn (primesAtMost x) χ‖ ≤
          (if 4600≤log x then 4.1 else 4.9)*√x*log x) :
    UpperBranchWide.NonprincipalPrimeBounds := by
  intro x d hx hl hd hd2 χ hχ
  have hh := lifted_at hx hl hd hd2 χ hχ (fun r _ => h x r hx hl)
  split_ifs at hh ⊢ with hlarge <;> linarith only [hh]

end ChenSections.UpperBranchCharacterLift
