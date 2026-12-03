import ChenSections.UpperErrorOAI.NumberTheory.Ostmann.Preliminaries.AdditiveSieveProof
import ChenSections.UpperErrorOAI.NumberTheory.Ostmann.Characters.PrimitiveCharacterEnergy

/-! Weighted Montgomery--Vaughan inequality used in Section 3.
The additive inequality and primitive Gauss energy are from openai/math,
Apache-2.0 (see UpperErrorOAI/NOTICE). Retaining q/φ(q) before summation
is needed for Chen's conductor weights. -/
namespace ChenSections.UpperErrorLargeSieve

open OAI.Ostmann
open scoped BigOperators ComplexConjugate

noncomputable def column {M q : ℕ} (J : ℤ) (a : Fin M → ℂ)
    (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ n, a n * χ ((J+(n.val:ℤ) : ℤ) : ZMod q)

private def unitsEquiv (q : ℕ) [NeZero q] :
    (ZMod q)ˣ ≃ {a : ℕ // a ∈ reducedNumerators q} where
  toFun u := ⟨(u : ZMod q).val, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (ZMod.val_lt _), ZMod.val_coe_unit_coprime u⟩⟩
  invFun a := ZMod.unitOfCoprime a.val (Finset.mem_filter.mp a.property).2
  left_inv _u := Units.ext (ZMod.natCast_zmod_val _)
  right_inv a := Subtype.ext (ZMod.val_natCast_of_lt
    (Finset.mem_range.mp (Finset.mem_filter.mp a.property).1))

private theorem addPhase (q : ℕ) [NeZero q] (h : ℕ) (n : ℤ) :
    sieveAdditivePhase q h n = ZMod.stdAddChar ((h : ZMod q) * (n : ZMod q)) := by
  have hh : (h : ZMod q) * (n : ZMod q) = (((h : ℤ) * n : ℤ) : ZMod q) := by
    push_cast
    rfl
  rw [hh, ZMod.stdAddChar_coe]
  unfold sieveAdditivePhase
  congr 1
  push_cast
  ring

theorem weighted_primitive_large_sieve (M Q : ℕ) (hM : 1 ≤ M) (hQ : 1 ≤ Q)
    (J : ℤ) (a : Fin M → ℂ) (family : (q : ℕ) → Finset (DirichletCharacter ℂ q))
    (hf : ∀ q ∈ Finset.Icc 1 Q, ∀ χ ∈ family q, χ.IsPrimitive) :
    (∑ q ∈ Finset.Icc 1 Q, (q:ℝ)/q.totient * ∑ χ ∈ family q, ‖column J a χ‖^2) ≤
      ((M:ℝ)+(Q:ℝ)^2) * ∑ n, ‖a n‖^2 := by
  classical
  refine le_trans (Finset.sum_le_sum (g := fun q =>
    ∑ b ∈ reducedNumerators q, ‖additiveSieveSum (fun n => star (a n)) J q b‖^2) ?_) ?_
  · intro q hq
    have hqpos : 0 < q := (Finset.mem_Icc.mp hq).1
    let : NeZero q := ⟨hqpos.ne'⟩
    have ht : (0:ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hqpos
    have h := primitive_inverse_energy (family q) (hf q hq) (fun n => star (a n))
      (fun n => ((J + (n.val:ℤ) : ℤ) : ZMod q))
    have hstar (χ : DirichletCharacter ℂ q) :
        ‖∑ n, star (a n) * χ⁻¹ ((J+(n.val:ℤ) : ℤ) : ZMod q)‖ = ‖column J a χ‖ := by
      rw [← norm_star (column J a χ)]
      congr 1
      simp only [column,star_sum,star_mul,MulChar.star_apply',mul_comm]
    simp only [hstar] at h
    have heq (f : ℕ → ℝ) : (∑ b ∈ reducedNumerators q, f b) =
        ∑ u : (ZMod q)ˣ, f (u:ZMod q).val := by
      rw [← Finset.sum_coe_sort]
      exact ((unitsEquiv q).sum_comp (fun b => f b.val)).symm
    rw [heq,div_mul_eq_mul_div,div_le_iff₀ ht]
    simpa only [additiveSieveSum,addPhase,ZMod.natCast_zmod_val,mul_comm] using h
  · simpa only [norm_star] using publishedAdditiveLargeSieve M Q hM hQ J (fun n => star (a n))

/-- Two nested finite Cauchy--Schwarz inequalities with the conductor weight retained. -/
private theorem conductor_cauchy {ι : Type*} {κ : ι → Type*}
    (s : Finset ι) (f : (r : ι) → Finset (κ r)) (w : ι → ℝ)
    (A B : (r : ι) → κ r → ℝ) (hw : ∀ r ∈ s, 0 ≤ w r) :
    (∑ r ∈ s, w r * ∑ c ∈ f r, A r c * B r c)^2 ≤
      (∑ r ∈ s, w r * ∑ c ∈ f r, (A r c)^2) *
      (∑ r ∈ s, w r * ∑ c ∈ f r, (B r c)^2) := by
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
  · exact fun r hr => mul_nonneg (hw r hr) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  · exact fun r hr => mul_nonneg (hw r hr) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  · intro r hr
    have h : (∑ c ∈ f r, A r c*B r c)^2 ≤
        (∑ c ∈ f r,(A r c)^2)*(∑ c ∈ f r,(B r c)^2) := by
      apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
      · exact fun _ _ => sq_nonneg _
      · exact fun _ _ => sq_nonneg _
      · exact fun _ _ => le_of_eq (by ring)
    calc
      _ = (w r)^2 * (∑ c ∈ f r,A r c*B r c)^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h (sq_nonneg _)
      _ = _ := by ring

/-- Any subset of an occupied dyadic block, with the manuscript's 1/φ(r)
weight. Each column permits arbitrary zero coefficients, e.g. a coprimality mask. -/
theorem dyadic_bilinear_large_sieve (M N Q : ℕ) (hM : 1 ≤ M) (hN : 1 ≤ N) (hQ : 1 ≤ Q)
    (R : ℝ) (hR : 0 < R) (s : Finset ℕ) (hs : s ⊆ Finset.Icc 1 Q)
    (hmin : ∀ q ∈ s, R ≤ (q:ℝ))
    (family : (q : ℕ) → Finset (DirichletCharacter ℂ q))
    (hf : ∀ q ∈ Finset.Icc 1 Q, ∀ χ ∈ family q, χ.IsPrimitive)
    (J K : ℤ) (a : Fin M → ℂ) (b : Fin N → ℂ) :
    (∑ q ∈ s, (1/(q.totient:ℝ)) * ∑ χ ∈ family q, ‖column J a χ‖*‖column K b χ‖) ≤
      Real.sqrt ((((M:ℝ)+(Q:ℝ)^2) * ∑ i, ‖a i‖^2) *
        (((N:ℝ)+(Q:ℝ)^2) * ∑ j, ‖b j‖^2)) / R := by
  classical
  apply (le_div_iff₀ hR).2
  rw [mul_comm, Finset.mul_sum]
  calc
    _ ≤ ∑ q ∈ s, (q:ℝ)/q.totient * ∑ χ ∈ family q, ‖column J a χ‖*‖column K b χ‖ := by
      apply Finset.sum_le_sum
      intro q hq
      rw [← mul_assoc, mul_one_div]
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (hmin q hq) (by positivity))
        (Finset.sum_nonneg (fun _ _ => by positivity))
    _ ≤ ∑ q ∈ Finset.Icc 1 Q, (q:ℝ)/q.totient *
          ∑ χ ∈ family q, ‖column J a χ‖*‖column K b χ‖ :=
      Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)
    _ ≤ _ := by
      apply Real.le_sqrt_of_sq_le
      refine (conductor_cauchy (Finset.Icc 1 Q) family (fun q => (q:ℝ)/q.totient)
        (fun _ χ => ‖column J a χ‖) (fun _ χ => ‖column K b χ‖)
        (fun _ _ => by positivity)).trans ?_
      exact mul_le_mul (weighted_primitive_large_sieve M Q hM hQ J a family hf)
        (weighted_primitive_large_sieve N Q hN hQ K b family hf) (by positivity) (by positivity)

/-- The numerical form in a rectangle X by Y. The coefficient 4 in 4R²
already suffices for the sharp additive sieve; the paper budgets 12. -/
theorem rectangle_norm_bound (M N Q : ℕ) (hM : 1 ≤ M) (hN : 1 ≤ N) (hQ : 1 ≤ Q)
    (R X Y : ℝ) (hR : 0 < R) (hmx : (M:ℝ) ≤ X) (hny : (N:ℝ) ≤ Y) (hQmax : (Q:ℝ) ≤ 2*R)
    (s : Finset ℕ) (hs : s ⊆ Finset.Icc 1 Q) (hmin : ∀ q ∈ s, R ≤ (q:ℝ))
    (family : (q : ℕ) → Finset (DirichletCharacter ℂ q))
    (hf : ∀ q ∈ Finset.Icc 1 Q, ∀ χ ∈ family q, χ.IsPrimitive)
    (J K : ℤ) (a : Fin M → ℂ) (b : Fin N → ℂ) (ha : ∀ i, ‖a i‖ ≤ 1) (hb : ∀ j, ‖b j‖ ≤ 1) :
    (∑ q ∈ s, (1/(q.totient:ℝ))*∑ χ ∈ family q, ‖column J a χ‖*‖column K b χ‖) ≤
      Real.sqrt ((X+4*R^2)*(Y+4*R^2)*(X*Y))/R := by
  have energy {T : ℕ} (c : Fin T → ℂ) (hc : ∀ i, ‖c i‖ ≤ 1) :
      ∑ i, ‖c i‖^2 ≤ (T:ℝ) := by
    calc
      _ ≤ ∑ _i : Fin T, (1:ℝ)^2 := Finset.sum_le_sum (fun i _ => by gcongr; exact hc i)
      _ = _ := by simp
  have hq : (Q:ℝ)^2 ≤ 4*R^2 := by
    calc
      _ ≤ (2*R)^2 := by gcongr
      _ = _ := by ring
  have hX := (Nat.cast_nonneg (α := ℝ) M).trans hmx
  have hY := (Nat.cast_nonneg (α := ℝ) N).trans hny
  refine (dyadic_bilinear_large_sieve M N Q hM hN hQ R hR s hs hmin family hf J K a b).trans ?_
  apply div_le_div_of_nonneg_right _ hR.le
  apply Real.sqrt_le_sqrt
  calc
    _ ≤ ((X+4*R^2)*X)*((Y+4*R^2)*Y) := by
      gcongr <;> first | exact (energy a ha).trans hmx | exact (energy b hb).trans hny
    _ = _ := by ring

end ChenSections.UpperErrorLargeSieve
