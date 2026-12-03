import ChenSections.SquarefreeCharacters
import Mathlib.Data.Nat.Squarefree

/-! Primitive-conductor fibers and the two imprimitive columns in §3. -/
namespace ChenSections.TailConductor

open Finset DirichletCharacter ChenSections.PrimitiveCharacters
open scoped Classical
noncomputable section

/-- Only divisors enter the conductor sums. Totalizing this map lets ordinary
finite sums express the change of character level without proof arguments. -/
def induce (r d : ℕ) (χ : DirichletCharacter ℂ r) : DirichletCharacter ℂ d :=
  if h : r ∣ d then changeLevel h χ else 1

private theorem conductor_fiber {r d : ℕ} [NeZero d] (hr : r ∣ d) (hr1 : r ≠ 1) :
    (primitiveFamily r).image (induce r d) =
      (Finset.univ.erase (1 : DirichletCharacter ℂ d)).filter (fun χ => χ.conductor = r) := by
  classical
  ext χ
  constructor
  · rintro h
    obtain ⟨ψ,hψ,rfl⟩ := mem_image.mp h
    have hprim : ψ.IsPrimitive := by simpa [primitiveFamily] using hψ
    have he : (induce r d ψ).conductor = r := by
      simp only [induce, dite_eq_left hr, conductor_changeLevel]
      exact hprim
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨fun hh => by rw [hh, conductor_one] at he; exact hr1 he.symm,
      mem_univ _⟩, he⟩
  · rintro h
    have he := (mem_filter.mp h).2
    subst r
    refine mem_image.mpr ⟨χ.primitiveCharacter, ?_, ?_⟩
    · simpa [primitiveFamily] using χ.primitiveCharacter_isPrimitive
    · simp [induce, χ.conductor_dvd_level, changeLevel_primitiveCharacter]

/-- Exact decomposition of every nonprincipal character at a positive level
by its primitive conductor. -/
theorem sum_by_conductor {d : ℕ} [NeZero d] (value : DirichletCharacter ℂ d → ℝ) :
    (∑ χ ∈ Finset.univ.erase 1, value χ) =
      ∑ r ∈ d.divisors.erase 1, ∑ ξ ∈ primitiveFamily r, value (induce r d ξ) := by
  classical
  calc
    _ = ∑ χ ∈ Finset.univ.erase 1, ∑ r ∈ d.divisors.erase 1,
          if χ.conductor = r then value χ else 0 := by
      apply sum_congr rfl; intro χ hχ
      have hc : χ.conductor ∈ d.divisors.erase 1 := mem_erase.mpr
        ⟨fun he => (mem_erase.mp hχ).1 (χ.eq_one_iff_conductor_eq_one.mpr he),
          Nat.mem_divisors.mpr ⟨χ.conductor_dvd_level, NeZero.ne d⟩⟩
      simp [hc]
    _ = ∑ r ∈ d.divisors.erase 1, ∑ χ ∈ Finset.univ.erase 1,
          if χ.conductor = r then value χ else 0 := Finset.sum_comm
    _ = _ := by
      apply sum_congr rfl; intro r hr
      have hd := Nat.dvd_of_mem_divisors (mem_erase.mp hr).2
      rw [← Finset.sum_filter, ← conductor_fiber hd (mem_erase.mp hr).1, Finset.sum_image]
      intro χ hχ ψ hψ he
      apply changeLevel_injective hd
      simpa [induce, hd] using he

/-- Evaluation after induction to rs. This identity includes integers
dividing the primitive conductor as well as those dividing s. -/
theorem induce_apply {r s : ℕ} (χ : DirichletCharacter ℂ r) (a : ℤ) :
    induce r (r*s) χ (a : ZMod (r*s)) =
      if IsCoprime a (s:ℤ) then χ (a : ZMod r) else 0 := by
  have hr : r ∣ r*s := dvd_mul_right _ _
  simp only [induce, dite_eq_left hr]
  by_cases hu : IsCoprime a ((r*s:ℕ):ℤ)
  · have hs := hu
    rw [Nat.cast_mul] at hs
    rw [ite_eq_left hs.of_mul_right_right, changeLevel_eq_cast_of_dvd' _ _ hu]
  · have hnu : ¬IsUnit (a : ZMod (r*s)) := by
      simpa [ZMod.coe_int_isUnit_iff_isCoprime, isCoprime_comm] using hu
    rw [MulChar.map_nonunit _ hnu]
    split_ifs with hs
    · have hnr : ¬IsCoprime a (r:ℤ) := fun h => hu (by rw [Nat.cast_mul]; exact h.mul_right hs)
      have hnu' : ¬IsUnit (a : ZMod r) := by
        simpa [ZMod.coe_int_isUnit_iff_isCoprime, isCoprime_comm] using hnr
      rw [χ.map_nonunit hnu']
    · rfl

def column {ι : Type*} {r : ℕ} (indices : Finset ι) (index : ι → ℤ)
    (weight : ι → ℂ) (χ : DirichletCharacter ℂ r) : ℂ :=
  ∑ i ∈ indices, weight i * χ ((index i : ℤ) : ZMod r)

def mask {ι : Type*} (s : ℕ) (index : ι → ℤ) (weight : ι → ℂ) (i : ι) : ℂ :=
  if IsCoprime (index i) (s:ℤ) then weight i else 0

theorem induced_column {ι : Type*} {r s : ℕ} (indices : Finset ι) (index : ι → ℤ)
    (weight : ι → ℂ) (χ : DirichletCharacter ℂ r) :
    column indices index weight (induce r (r*s) χ) =
      column indices index (mask s index weight) χ := by
  unfold column
  apply sum_congr rfl; intro i hi
  rw [induce_apply]
  by_cases h : IsCoprime (index i) (s:ℤ) <;> simp [mask, h]

def cofactors (H : ℕ) := (Icc 1 H).filter fun n : ℕ => Squarefree n ∧ Odd n

def conductors (H s : ℕ) := (Icc 2 (H/s)).filter fun r : ℕ => Squarefree r

private theorem regroup_divisors (H : ℕ) (moduli : Finset ℕ)
    (hm : ∀ d ∈ moduli, Squarefree d ∧ Odd d ∧ d ≤ H)
    (cost : ℕ → ℕ → ℝ) (hcost : ∀ s r, 0 ≤ cost s r) :
    (∑ d ∈ moduli, ∑ r ∈ d.divisors.erase 1, cost (d/r) r) ≤
      ∑ s ∈ cofactors H, ∑ r ∈ conductors H s, cost s r := by
  classical
  let domain := moduli.sigma fun d => d.divisors.erase 1
  let target := (cofactors H).sigma (conductors H)
  let f (x : (Σ _ : ℕ, ℕ)) : (Σ _ : ℕ, ℕ) := ⟨x.1/x.2, x.2⟩
  have hmul (x : Σ _ : ℕ, ℕ) (hx : x ∈ domain) : (x.1 / x.2) * x.2 = x.1 :=
    Nat.div_mul_cancel (Nat.dvd_of_mem_divisors (mem_erase.mp (mem_sigma.mp hx).2).2)
  have hmap : domain.image f ⊆ target := by
    intro y hy
    obtain ⟨⟨d,r⟩,hdr,rfl⟩ := mem_image.mp hy
    obtain ⟨hd,hr⟩ := mem_sigma.mp hdr
    have ⟨hsq,ho,hH⟩ := hm d hd
    have hrd := Nat.dvd_of_mem_divisors (mem_erase.mp hr).2
    have hpr := Nat.pos_of_mem_divisors (mem_erase.mp hr).2
    change 0 < r at hpr
    have hr1 : r ≠ 1 := (mem_erase.mp hr).1
    have hgt : 2 ≤ r := by omega
    have hc : d/r ∣ d := ⟨r,(Nat.div_mul_cancel hrd).symm⟩
    have hd0 := Nat.pos_of_ne_zero hsq.ne_zero
    have hc0 : 0 < d/r := Nat.div_pos (Nat.le_of_dvd hd0 hrd) hpr
    apply mem_sigma.mpr
    refine ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hc0,(Nat.div_le_self _ _).trans hH⟩,
      hsq.squarefree_of_dvd hc, ho.of_dvd_nat hc⟩, ?_⟩
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hgt, (Nat.le_div_iff_mul_le hc0).mpr ?_⟩,
      hsq.squarefree_of_dvd hrd⟩
    rwa [mul_comm, Nat.div_mul_cancel hrd]
  have hinj : Set.InjOn f (↑domain : Set (Σ _ : ℕ, ℕ)) := by
    rintro ⟨d,r⟩ hd ⟨e,t⟩ he h
    have ht : r=t := congrArg (fun x : Σ _ : ℕ, ℕ => x.2) h
    subst t
    have hde : d/r=e/r := congrArg Sigma.fst h
    have hd' : d/r*r=d := hmul ⟨d,r⟩ hd
    have he' : e/r*r=e := hmul ⟨e,r⟩ he
    rw [hde, he'] at hd'
    cases hd'; rfl
  calc
    _ = ∑ x ∈ domain, cost (x.1/x.2) x.2 := sum_sigma' .. 
    _ = ∑ y ∈ domain.image f, cost y.1 y.2 := by rw [Finset.sum_image hinj]
    _ ≤ ∑ y ∈ target, cost y.1 y.2 := Finset.sum_le_sum_of_subset_of_nonneg hmap
      (fun y _ _ => hcost _ _)
    _ = _ := (sum_sigma' ..).symm

def primitiveColumnCost {ι κ : Type*} (left : Finset ι) (right : Finset κ)
    (x : ι → ℤ) (y : κ → ℤ) (a : ι → ℂ) (b : κ → ℂ) (s r : ℕ) : ℝ :=
  (∑ χ ∈ primitiveFamily r, ‖column left x (mask s x a) χ‖ * ‖column right y (mask s y b) χ‖)
      / r.totient / s.totient

/-- The full tail sum passes to the primitive conductor and cofactor. The
cofactor remains odd, as required for the reciprocal-totient estimate. -/
theorem nonprincipal_to_primitive {ι κ : Type*} (left : Finset ι) (right : Finset κ)
    (x : ι → ℤ) (y : κ → ℤ) (a : ι → ℂ) (b : κ → ℂ)
    (H : ℕ) (moduli : Finset ℕ) (hm : ∀ d ∈ moduli, Squarefree d ∧ Odd d ∧ d ≤ H) :
    (∑ d ∈ moduli, (∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ d),
      ‖column left x a χ‖ * ‖column right y b χ‖) / (d.totient:ℝ)) ≤
      ∑ s ∈ cofactors H, ∑ r ∈ conductors H s, primitiveColumnCost left right x y a b s r := by
  classical
  refine le_trans (le_of_eq (Finset.sum_congr rfl (fun d hd => ?_)))
    (regroup_divisors H moduli hm (primitiveColumnCost left right x y a b)
      (fun s r => by unfold primitiveColumnCost; positivity))
  let : NeZero d := ⟨(hm d hd).1.ne_zero⟩
  rw [sum_by_conductor, sum_div]
  apply sum_congr rfl
  intro r hr
  have hrd := Nat.dvd_of_mem_divisors (mem_erase.mp hr).2
  have hpr := Nat.pos_of_mem_divisors (mem_erase.mp hr).2
  have hsq := (hm d hd).1
  obtain ⟨s,rfl⟩ := hrd
  have hc := Nat.coprime_of_squarefree_mul hsq
  rw [Nat.totient_mul hc, Nat.cast_mul, Nat.mul_div_cancel_left _ hpr]
  simp only [induced_column, primitiveColumnCost, div_div]

end
end ChenSections.TailConductor
