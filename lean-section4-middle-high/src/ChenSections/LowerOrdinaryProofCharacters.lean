import ChenSections.LowerOrdinaryProof
import ChenSections.SquarefreeCharacters
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-! The ordinary lower sieve after regrouping into primitive conductors.
This is an identity for the actual character projectors, including the
Fourier coefficient at each conductor. -/

namespace ChenSections.LowerOrdinaryProof

open SquarefreeCharacters LowerArithmetic
open scoped BigOperators Classical
noncomputable section

theorem squarefree_prime_product (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p) :
    Squarefree (∏ p ∈ S, p) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert q S hq ih =>
    have hpr := hS q (Finset.mem_insert_self q S)
    have hrest : ∀ p ∈ S, Nat.Prime p := fun p hp => hS p (Finset.mem_insert_of_mem hp)
    have hc : q.Coprime (∏ p ∈ S, p) := Nat.coprime_prod_right_iff.mpr (fun p hp =>
      (Nat.coprime_primes hpr (hrest p hp)).2 (by rintro rfl; exact hq hp))
    rw [Finset.prod_insert hq, Nat.squarefree_mul hc]
    exact ⟨hpr.squarefree, ih hrest⟩

private theorem coprime_subproduct {x : ℤ} {S P : Finset ℕ} (hS : S ⊆ P)
    (hx : IsCoprime x ((∏ p ∈ P, p : ℕ) : ℤ)) : IsCoprime x ((∏ p ∈ S, p : ℕ) : ℤ) := by
  rw [← Finset.prod_sdiff (f := fun p : ℕ => p) hS, Nat.cast_mul] at hx
  exact hx.of_mul_right_right

def residueIndicator (a b : ℤ) (p : ℕ) : ℂ := if (p : ℤ) ∣ b-a then 1 else 0
def primeDensity (p : ℕ) : ℂ := 1 / ((p : ℂ)-1)

def lowerConductorWeight (P S : Finset ℕ) : ℂ :=
  (-1 : ℂ)^S.card * ∏ p ∈ P \ S, (1 - primeDensity p)

/-- Decomposition of the exact small-prime sieve into actual primitive
families. The factor 1/φ(f) is in primitiveInner, as in the manuscript. -/
theorem lower_primitive_kernel (P : Finset ℕ) (a b : ℤ) (hP : ∀ p ∈ P, Nat.Prime p)
    (ha : IsCoprime a ((∏ p ∈ P, p : ℕ) : ℤ)) (hb : IsCoprime b ((∏ p ∈ P, p : ℕ) : ℤ)) :
    (if ∀ p ∈ P, ¬(p : ℤ) ∣ b-a then (1 : ℂ) else 0) =
      ∑ S ∈ P.powerset, lowerConductorWeight P S * primitiveInner (∏ p ∈ S, p) a b := by
  classical
  have hind : (if ∀ p ∈ P, ¬(p : ℤ) ∣ b-a then (1 : ℂ) else 0) =
      ∏ p ∈ P, (1 - residueIndicator a b p) := by
    by_cases h : ∀ p ∈ P, ¬(p : ℤ) ∣ b-a
    · rw [ite_eq_left h]
      symm
      exact Finset.prod_eq_one (fun p hp => by simp [residueIndicator,h p hp])
    · rw [ite_eq_right h]
      push Not at h
      obtain ⟨p,hp,hdiv⟩ := h
      symm
      exact Finset.prod_eq_zero hp (by simp [residueIndicator,hdiv])
  calc
    _ = _ := hind
    _ = ∏ p ∈ P, ((1-primeDensity p) - (residueIndicator a b p - primeDensity p)) := by
      exact Finset.prod_congr rfl (fun p _ => by ring)
    _ = _ := by
      rw [Finset.prod_sub]
      apply Finset.sum_congr rfl
      intro S hmem
      have hsub := Finset.mem_powerset.mp hmem
      have hpr : ∀ p ∈ S, Nat.Prime p := fun p hp => hP p (hsub hp)
      rw [squarefreePrimitiveProjector (squarefree_prime_product S hpr) a b
        (coprime_subproduct hsub ha) (coprime_subproduct hsub hb), Nat.primeFactors_prod hpr]
      rfl

/-- The exact primitive character sums in a pruned sieve, for an arbitrary
finite input sequence and arbitrary (possibly complex) weights. -/
theorem lower_primitive_sum (P inputs : Finset ℕ) (a : ℤ) (weight : ℕ → ℂ)
    (hP : ∀ p ∈ P, Nat.Prime p) (ha : IsCoprime a ((∏ p ∈ P, p : ℕ) : ℤ))
    (hinput : ∀ n ∈ inputs, IsCoprime (n : ℤ) ((∏ p ∈ P, p : ℕ) : ℤ)) :
    (∑ n ∈ inputs.filter (fun n : ℕ => ∀ p ∈ P, ¬(p : ℤ) ∣ (n : ℤ)-a), weight n) =
      ∑ S ∈ P.powerset, lowerConductorWeight P S *
        ((∑ χ ∈ PrimitiveCharacters.primitiveFamily (∏ p ∈ S, p),
          star (χ (a : ZMod (∏ p ∈ S, p))) *
            ∑ n ∈ inputs, weight n * χ (n : ZMod (∏ p ∈ S, p))) /
          ((∏ p ∈ S, p : ℕ).totient : ℂ)) := by
  classical
  rw [Finset.sum_filter]
  calc
    _ = ∑ n ∈ inputs, weight n * ∑ S ∈ P.powerset,
        lowerConductorWeight P S * primitiveInner (∏ p ∈ S, p) a n := by
      apply Finset.sum_congr rfl
      intro n hn
      rw [← lower_primitive_kernel P a n hP ha (hinput n hn)]
      split <;> simp
    _ = _ := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro S _
      unfold primitiveInner
      simp_rw [div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro χ _
      simp only [Int.cast_natCast]
      apply Finset.sum_congr rfl
      intro n _
      ring

def prunedInputs (N : ℕ) : Finset ℕ :=
  (Finset.range N).filter (fun n : ℕ => n.Coprime N ∧
    ∀ p ∈ LowerOrdinary.firstCellSievePrimes N, ¬p ∣ n)

def prunedLowerMass (N : ℕ) : ℝ :=
  ∑ n ∈ (rawSurvivors N).filter
    (fun n => ∀ p ∈ LowerOrdinary.firstCellSievePrimes N, ¬p ∣ n), mangoldtWeight N n

theorem prunedLowerMass_le (N : ℕ) : prunedLowerMass N ≤ siftedProgression N 1 := by
  simp only [siftedProgression, one_dvd, ite_true, prunedLowerMass]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..) fun n hn _ =>
    mangoldtWeight_nonneg (Finset.mem_range.mp (Finset.mem_filter.mp hn).1)

private theorem int_difference_dvd {p N n : ℕ} (hn : n ≤ N) :
    (p : ℤ) ∣ (n : ℤ) - N ↔ p ∣ N-n := by
  rw [← dvd_neg, neg_sub, ← Nat.cast_sub hn]
  exact Int.natCast_dvd_natCast

/-- The grouped character sums have the exact same inputs and weights as
the manuscript's lower sieve after its prescribed prime chains are removed. -/
theorem actual_lower_primitive_sum (N : ℕ) :
    (prunedLowerMass N : ℂ) =
      ∑ S ∈ (LowerOrdinary.firstCellSievePrimes N).powerset,
        lowerConductorWeight (LowerOrdinary.firstCellSievePrimes N) S *
        ((∑ χ ∈ PrimitiveCharacters.primitiveFamily (∏ p ∈ S, p),
          star (χ ((N : ℤ) : ZMod (∏ p ∈ S, p))) *
            ∑ n ∈ prunedInputs N, (mangoldtWeight N n : ℂ) * χ (n : ZMod (∏ p ∈ S, p))) /
          ((∏ p ∈ S, p : ℕ).totient : ℂ)) := by
  let P := LowerOrdinary.firstCellSievePrimes N
  have hp (p : ℕ) (h : p ∈ P) : Nat.Prime p := (LowerOrdinary.mem_firstCellSievePrimes.mp h).1
  have hN : N.Coprime (∏ p ∈ P, p) := Nat.coprime_prod_right_iff.mpr
    (fun p h => ((hp p h).coprime_iff_not_dvd.mpr (LowerOrdinary.mem_firstCellSievePrimes.mp h).2.2.2).symm)
  have hcop (n : ℕ) (hn : n ∈ prunedInputs N) : IsCoprime (n : ℤ) ((∏ p ∈ P, p : ℕ) : ℤ) := by
    apply Nat.isCoprime_iff_coprime.mpr
    apply Nat.coprime_prod_right_iff.mpr
    intro p h
    exact ((hp p h).coprime_iff_not_dvd.mpr ((Finset.mem_filter.mp hn).2.2 p h)).symm
  have heq : (rawSurvivors N).filter (fun n => ∀ p ∈ P, ¬p ∣ n) =
      (prunedInputs N).filter (fun n : ℕ => ∀ p ∈ P, ¬(p : ℤ) ∣ (n : ℤ)-N) := by
    ext n
    by_cases hlt : n < N
    · simp only [Finset.mem_filter, mem_rawSurvivors_iff N n hlt, prunedInputs, Finset.mem_range,
        hlt, true_and, int_difference_dvd hlt.le, P]
      tauto
    · simp [rawSurvivors,prunedInputs,hlt]
  convert lower_primitive_sum P (prunedInputs N) N (fun n => (mangoldtWeight N n : ℂ))
      hp hN.isCoprime hcop using 1
  unfold prunedLowerMass
  rw [Complex.ofReal_sum, ← heq]

/-- The true size of the primitive family divided by φ of its conductor. -/
theorem primitive_family_mass (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p) :
    ((PrimitiveCharacters.primitiveFamily (∏ p ∈ S, p)).card : ℝ) /
      ((∏ p ∈ S, p : ℕ).totient : ℝ) = ∏ p ∈ S, (1-1/((p : ℝ)-1)) := by
  have h := squarefreePrimitiveProjector (squarefree_prime_product S hS) 1 1
    ⟨1,0,by simp⟩ ⟨1,0,by simp⟩
  rw [Nat.primeFactors_prod hS] at h
  apply Complex.ofReal_injective
  push_cast
  simpa [primitiveInner] using h

/-- After weighting the actual primitive family, every head conductor has
exactly the same absolute mass, as used in the error budget. -/
theorem exact_mass_per_conductor (P S : Finset ℕ) (hs : S ⊆ P)
    (hp : ∀ p ∈ P, Nat.Prime p ∧ 2 < p) :
    ‖lowerConductorWeight P S‖ *
      (((PrimitiveCharacters.primitiveFamily (∏ p ∈ S, p)).card : ℝ) /
        ((∏ p ∈ S, p : ℕ).totient : ℝ)) = ∏ p ∈ P, (1-1/((p : ℝ)-1)) := by
  rw [primitive_family_mass S (fun p h => (hp p (hs h)).1)]
  have hnorm (p : ℕ) (hmem : p ∈ P \ S) : ‖1 - primeDensity p‖ = 1-1/((p : ℝ)-1) := by
    have hl : (2 : ℝ) < p := by exact_mod_cast (hp p (Finset.mem_sdiff.mp hmem).1).2
    have hn : 0 ≤ 1-1/((p : ℝ)-1) := sub_nonneg.mpr ((div_le_one (by linarith)).mpr (by linarith))
    have heq : (1-primeDensity p) = ((1-1/((p : ℝ)-1) : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [heq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hn]
  simp only [lowerConductorWeight, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_prod]
  rw [Finset.prod_congr rfl hnorm, Finset.prod_sdiff hs]

theorem subset_mass_first_moment (P : Finset ℕ) (w : ℕ → ℝ) :
    (∑ S ∈ P.powerset, ∑ p ∈ S, w p) =
      (2 : ℝ)^P.card * (∑ p ∈ P, w p)/2 := by
  classical
  induction P using Finset.induction_on with
  | empty => simp
  | @insert q P hq ih =>
    have hs (S : Finset ℕ) (hS : S ∈ P.powerset) :
        (∑ p ∈ insert q S, w p) = w q + ∑ p ∈ S, w p := by
      rw [Finset.sum_insert (fun h => hq ((Finset.mem_powerset.mp hS) h))]
    rw [Finset.sum_powerset_insert hq, Finset.sum_congr rfl hs, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_powerset, Finset.card_insert_of_notMem hq, Finset.sum_insert hq, ih]
    simp only [nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,pow_succ]
    ring

theorem conductor_log_sum (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p) :
    (∑ S ∈ P.powerset, Real.log ((∏ p ∈ S, p : ℕ) : ℝ)) =
      (2 : ℝ)^P.card * (∑ p ∈ P, Real.log (p : ℝ))/2 := by
  rw [← subset_mass_first_moment]
  apply Finset.sum_congr rfl
  intro S hS
  rw [Nat.cast_prod, Real.log_prod]
  intro p hp
  exact_mod_cast (hP p (Finset.mem_powerset.mp hS hp)).ne_zero

/-- Exact total of the conductor terms in the lower explicit formula,
including the unique principal pole. -/
theorem conductor_error_sum (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p) :
    (∑ S ∈ P.powerset, ((50/193 : ℝ)*Real.log ((∏ p ∈ S, p : ℕ) : ℝ) -
      1/16+0.00001 + (if S = ∅ then 0.61 else 0))) =
      (2 : ℝ)^P.card * (-1/16 + 0.00001 + (25/193) * ∑ p ∈ P, Real.log (p : ℝ)) + 0.61 := by
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, nsmul_eq_mul, Finset.sum_ite_eq', Finset.empty_mem_powerset, ite_true,
    Finset.card_powerset, Nat.cast_pow, Nat.cast_ofNat, conductor_log_sum P hP]
  ring

end
end ChenSections.LowerOrdinaryProof
