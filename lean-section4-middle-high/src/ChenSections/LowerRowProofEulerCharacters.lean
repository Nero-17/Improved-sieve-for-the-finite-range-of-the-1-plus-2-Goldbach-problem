import ChenSections.LowerOrdinaryProofOuterPruning

/-! Primitive character orthogonality for the ordinary outer columns of §2. -/

namespace ChenSections.LowerRowProof

open DirichletCharacter ChenSections.SquarefreeCharacters
open scoped BigOperators Classical
noncomputable section

private theorem character_zero_of_not_coprime {m n : ℕ} (χ : DirichletCharacter ℂ m)
    (h : ¬n.Coprime m) : χ (n : ZMod m) = 0 := by
  simpa using (χ.apply_eq_zero_iff (n : ℤ)).2 (fun hn => h (Nat.isCoprime_iff_coprime.mp hn))

/-- Away from the outer level the primitive representative has the CRT product value,
including at the nonunits of the primitive inner level. -/
theorem primitive_glue_value {v u n : ℕ} [NeZero v] [NeZero u] (hc : v.Coprime u)
    (hn : n.Coprime v) (χ : DirichletCharacter ℂ u) (hχ : χ.IsPrimitive)
    (ξ : DirichletCharacter ℂ v) :
    (glue v u (ξ,χ)).primitiveCharacter (n : ZMod (glue v u (ξ,χ)).conductor) =
      ξ (n : ZMod v) * χ (n : ZMod u) := by
  by_cases hu : n.Coprime u
  · have hnu := hn.mul_right hu
    rw [← LowerOrdinaryProof.primitive_value_on_coprime _ hnu]
    simpa using glue_apply ξ χ (n : ℤ) hnu.isCoprime
  · rw [character_zero_of_not_coprime χ hu, mul_zero]
    apply character_zero_of_not_coprime
    rw [conductor_glue hc, show χ.conductor = u from hχ]
    exact fun h => hu (h.of_dvd_right (dvd_mul_left _ _))

/-- On units of the outer level the complete character family selects exactly the
residue 1 modulo the entire outer level. -/
theorem sum_primitive_glue_of_coprime {v u n : ℕ} [NeZero v] [NeZero u]
    (hc : v.Coprime u) (hn : n.Coprime v) (χ : DirichletCharacter ℂ u) (hχ : χ.IsPrimitive) :
    (∑ ξ : DirichletCharacter ℂ v,
      (glue v u (ξ,χ)).primitiveCharacter (n : ZMod (glue v u (ξ,χ)).conductor)) =
      (if (n : ZMod v) = 1 then (v.totient : ℂ) else 0) * χ (n : ZMod u) := by
  simp only [primitive_glue_value hc hn χ hχ, ← Finset.sum_mul, sum_characters_eq]

/-- At a multiple of the outer prime only the principal outer character can contribute. -/
theorem sum_primitive_glue_at_outer_prime {q j u n : ℕ} [NeZero (q^j)] [NeZero u]
    (hq : q.Prime) (hc : (q^j).Coprime u) (hn : q ∣ n) (χ : DirichletCharacter ℂ u) :
    (∑ ξ : DirichletCharacter ℂ (q^j),
      (glue (q^j) u (ξ,χ)).primitiveCharacter (n : ZMod (glue (q^j) u (ξ,χ)).conductor)) =
      (glue (q^j) u (1,χ)).primitiveCharacter (n : ZMod (glue (q^j) u (1,χ)).conductor) := by
  apply Finset.sum_eq_single 1
  · intro ξ _ hξ
    apply character_zero_of_not_coprime
    rw [conductor_glue hc]
    obtain ⟨i, hi, heq⟩ := (Nat.dvd_prime_pow hq).mp ξ.conductor_dvd_level
    have hi' : i ≠ 0 := by
      intro h
      exact hξ (ξ.eq_one_iff_conductor_eq_one.mpr (by simpa [h] using heq))
    have hqξ : q ∣ ξ.conductor := heq ▸ dvd_pow_self q hi'
    intro hcop
    exact hq.not_dvd_one (by
      rw [← hcop.gcd_eq_one]
      exact Nat.dvd_gcd hn (hqξ.trans (dvd_mul_right _ _)))
  · simp

end
end ChenSections.LowerRowProof
