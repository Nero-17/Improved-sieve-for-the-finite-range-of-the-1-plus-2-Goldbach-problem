import ChenSections.LowerOrdinaryProofUpperMoment
import ChenSections.LowerOrdinaryProofUpperMass

/-! The unique principal term and the centered quadratic remainder
in every head-and-tail mixed Fourier moment. -/

namespace ChenSections.LowerOrdinaryProof

open SquarefreeCharacters PrimitiveCharacters DirichletCharacter
open scoped BigOperators Classical
noncomputable section

def mixedFamily (v u : ℕ) : Finset (DirichletCharacter ℂ (v*u)) :=
  ((Finset.univ : Finset (DirichletCharacter ℂ v)) ×ˢ primitiveFamily u).image (glue v u)

theorem principal_in_mixed {v u : ℕ} [NeZero v] [NeZero u] (hv : v.Coprime u) :
    (1 : DirichletCharacter ℂ (v*u)) ∈ mixedFamily v u ↔ u=1 := by
  constructor
  · intro h
    obtain ⟨⟨ξ,χ⟩,hm,he⟩ := Finset.mem_image.mp h
    have hp : (ξ,χ) = (1 : DirichletCharacter ℂ v × DirichletCharacter ℂ u) :=
      (glue_bijective hv).injective (he.trans (map_one (glue v u)).symm)
    have hχ : χ=1 := congrArg Prod.snd hp
    have hprim : χ.IsPrimitive := (Finset.mem_filter.mp (Finset.mem_product.mp hm).2).2
    rw [isPrimitive_def,hχ,conductor_one] at hprim
    exact hprim.symm
  · rintro rfl
    apply Finset.mem_image.mpr
    exact ⟨1,Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, isPrimitive_one_level_one⟩⟩,map_one _⟩

theorem prime_level_one (E : Finset ℕ) (hE : ∀ p ∈ E, Nat.Prime p) :
    (∏ p ∈ E, p)=1 ↔ E=∅ := by
  constructor
  · intro he
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p hp
    have hd := Finset.dvd_prod_of_mem (f := fun p : ℕ => p) hp
    rw [he] at hd
    exact (hE p hp).not_dvd_one hd
  · rintro rfl
    simp

def centeredHeadMoment (N v : ℕ) (H E : Finset ℕ) : ℂ :=
  ∑ S ∈ H.powerset, lowerConductorWeight H S *
    ((∑ χ ∈ mixedFamily v (∏ p ∈ S ∪ E, p), (weightedOuterColumn N v (v * (∏ p ∈ S ∪ E, p)) χ -
      (if χ=1 then (N : ℂ)/6 else 0))) / ((v * (∏ p ∈ S ∪ E, p) : ℕ).totient : ℂ))

theorem centered_head_identity {v : ℕ} [NeZero v] (N : ℕ) (H E : Finset ℕ)
    (hpr : ∀ p ∈ H ∪ E, Nat.Prime p) (hv : v.Coprime (∏ p ∈ H ∪ E, p)) :
    headMoment N v H E = centeredHeadMoment N v H E +
      if E=∅ then ((N : ℂ)/6)/(v.totient : ℂ) * ∏ p ∈ H, (1-primeDensity p) else 0 := by
  have hconst (S : Finset ℕ) (hS : S ∈ H.powerset) :
      (∑ χ ∈ mixedFamily v (∏ p ∈ S ∪ E, p), if χ=1 then (N : ℂ)/6 else 0) =
        if S=∅ ∧ E=∅ then (N : ℂ)/6 else 0 := by
    have hs := Finset.mem_powerset.mp hS
    have hu : S ∪ E ⊆ H ∪ E := Finset.union_subset_union_left hs
    have hp (p : ℕ) (h : p ∈ S ∪ E) := hpr p (hu h)
    let : NeZero (∏ p ∈ S ∪ E, p) := ⟨(squarefree_prime_product _ hp).ne_zero⟩
    have hc := Nat.coprime_prod_right_iff.mpr (fun p h => Nat.coprime_prod_right_iff.mp hv p (hu h))
    simp [principal_in_mixed hc,prime_level_one _ hp]
  have he : headMoment N v H E - centeredHeadMoment N v H E =
      ∑ S ∈ H.powerset, lowerConductorWeight H S * ((if S=∅ ∧ E=∅ then (N : ℂ)/6 else 0) /
        ((v * (∏ p ∈ S ∪ E, p) : ℕ).totient : ℂ)) := by
    unfold headMoment centeredHeadMoment
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro S hS
    rw [Finset.sum_sub_distrib,sub_div,mul_sub,← hconst S hS]
    unfold mixedFamily
    abel
  rw [← sub_eq_iff_eq_add']
  apply he.trans
  by_cases hempty : E=∅
  · subst E
    rw [Finset.sum_eq_single ∅]
    · simp [lowerConductorWeight,mul_comm]
    · intro S hS hne
      simp [hne]
    · simp
  · simp [hempty]

/-- The sum over outer characters is averaged separately for each true
inner primitive character before summation over the head powerset. -/
theorem centered_head_bound {v : ℕ} [NeZero v] (N : ℕ) (H E : Finset ℕ) (hd : Disjoint H E)
    (hpr : ∀ p ∈ H ∪ E, Nat.Prime p ∧ 2 < p) (hv : v.Coprime (∏ p ∈ H ∪ E, p))
    (B : Finset ℕ → ℝ)
    (havg : ∀ S ∈ H.powerset, ∀ χ ∈ primitiveFamily (∏ p ∈ S ∪ E, p),
      (∑ ξ : DirichletCharacter ℂ v, ‖weightedOuterColumn N v (v*(∏ p ∈ S ∪ E, p))
          (glue v (∏ p ∈ S ∪ E, p) (ξ,χ)) -
         (if glue v (∏ p ∈ S ∪ E, p) (ξ,χ) = 1 then (N : ℂ)/6 else 0)‖) ≤ (v.totient : ℝ)*B S) :
    ‖centeredHeadMoment N v H E‖ ≤
      ((∏ p ∈ H, (1-1/((p : ℝ)-1))) * ∏ p ∈ E, (1-1/((p : ℝ)-1))) * ∑ S ∈ H.powerset, B S := by
  rw [Finset.mul_sum]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro S hS
  have hs := Finset.mem_powerset.mp hS
  have hu : S ∪ E ⊆ H ∪ E := Finset.union_subset_union_left hs
  exact mixed_character_triangle H S E hs hd hpr (Nat.coprime_prod_right_iff.mpr
    (fun p h => Nat.coprime_prod_right_iff.mp hv p (hu h))) (fun χ => weightedOuterColumn N v _ χ -
      if χ=1 then (N : ℂ)/6 else 0) (B S) (havg S hS)

theorem head_log_average (H E : Finset ℕ) (hd : Disjoint H E)
    (hpr : ∀ p ∈ H ∪ E, p.Prime) (base slope : ℝ) :
    (∑ S ∈ H.powerset, (base + slope*Real.log ((∏ p ∈ S ∪ E, p : ℕ) : ℝ))) =
      (2 : ℝ)^H.card * (base + slope*(Real.log ((∏ p ∈ E, p : ℕ) : ℝ) +
        (∑ p ∈ H, Real.log (p : ℝ))/2)) := by
  have hH (p : ℕ) (h : p ∈ H) := hpr p (Finset.mem_union_left _ h)
  have hE (p : ℕ) (h : p ∈ E) := hpr p (Finset.mem_union_right _ h)
  have hnE : (∏ p ∈ E, p : ℕ) ≠ 0 := (squarefree_prime_product E hE).ne_zero
  have he (S : Finset ℕ) (hS : S ∈ H.powerset) :
      Real.log ((∏ p ∈ S ∪ E, p : ℕ) : ℝ) = Real.log ((∏ p ∈ S, p : ℕ) : ℝ) +
        Real.log ((∏ p ∈ E, p : ℕ) : ℝ) := by
    have hs := Finset.mem_powerset.mp hS
    have hnS := (squarefree_prime_product S (fun p h => hH p (hs h))).ne_zero
    rw [Finset.prod_union (hd.mono_left hs),Nat.cast_mul,Real.log_mul (by exact_mod_cast hnS) (by exact_mod_cast hnE)]
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_congr rfl he,Finset.sum_add_distrib,
    conductor_log_sum H hH]
  simp only [Finset.sum_const,Finset.card_powerset,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
  ring

theorem centered_head_log_bound {v : ℕ} [NeZero v] (N : ℕ) (H E : Finset ℕ) (hd : Disjoint H E)
    (hpr : ∀ p ∈ H ∪ E, Nat.Prime p ∧ 2 < p) (hv : v.Coprime (∏ p ∈ H ∪ E, p)) (base : ℝ)
    (havg : ∀ S ∈ H.powerset, ∀ χ ∈ primitiveFamily (∏ p ∈ S ∪ E, p),
      (∑ ξ : DirichletCharacter ℂ v, ‖weightedOuterColumn N v (v*(∏ p ∈ S ∪ E, p))
          (glue v (∏ p ∈ S ∪ E, p) (ξ,χ)) -
         (if glue v (∏ p ∈ S ∪ E, p) (ξ,χ) = 1 then (N : ℂ)/6 else 0)‖) ≤
        (v.totient : ℝ)*(Real.sqrt N*(base+(50/193)*Real.log ((∏ p ∈ S ∪ E, p : ℕ) : ℝ)))) :
    ‖centeredHeadMoment N v H E‖ ≤
      ((∏ p ∈ H, (1-1/((p : ℝ)-1))) * ∏ p ∈ E, (1-1/((p : ℝ)-1))) * Real.sqrt N *
        (2 : ℝ)^H.card * (base+(50/193)*(Real.log ((∏ p ∈ E, p : ℕ) : ℝ) +
          (∑ p ∈ H, Real.log (p : ℝ))/2)) := by
  have h := centered_head_bound N H E hd hpr hv
    (fun S => Real.sqrt N*(base+(50/193)*Real.log ((∏ p ∈ S ∪ E, p : ℕ) : ℝ))) havg
  rw [← Finset.mul_sum,head_log_average H E hd (fun p hp => (hpr p hp).1)] at h
  exact h.trans_eq (by ring)

end
end ChenSections.LowerOrdinaryProof
