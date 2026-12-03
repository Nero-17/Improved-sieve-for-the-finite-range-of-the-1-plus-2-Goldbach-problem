import Mathlib

namespace ChenSections.SectionFourPrincipal

open Finset
noncomputable section

def primesUpTo (v : ℝ) : Finset ℕ := (Icc 0 ⌊v⌋₊).filter Nat.Prime

theorem primesUpTo_mono {v w : ℝ} (h : v ≤ w) : primesUpTo v ⊆ primesUpTo w := by
  intro p hp
  simp only [primesUpTo,mem_filter,mem_Icc] at hp ⊢
  exact ⟨⟨hp.1.1,hp.1.2.trans (Nat.floor_mono h)⟩,hp.2⟩

def primeMoment (k : ℕ) (v : ℝ) : ℝ := ∑ p ∈ primesUpTo v, (p:ℝ)^k

theorem moment_band {r U : ℝ} (h : r≤U) (k : ℕ) :
    (∑ s ∈ primesUpTo U \ primesUpTo r, (s:ℝ)^k) = primeMoment k U-primeMoment k r := by
  apply eq_sub_iff_add_eq.mpr
  exact Finset.sum_sdiff (primesUpTo_mono h)

/-- Equation (7), with the strict lower endpoint and the weight normalized at M. -/
theorem triangular_last_prime {M q r : ℝ} (hM : 0<M) (hq : 0<q) (hr : 0<r)
    (hcut : r≤M/(q*r)) :
    (∑ s ∈ primesUpTo (M/(q*r)) \ primesUpTo r, q*r*(s:ℝ)/M) =
      (M/(q*r)) * (primeMoment 1 (M/(q*r))-primeMoment 1 r)/(M/(q*r))^2 := by
  have h := moment_band hcut 1
  simp only [pow_one] at h
  simp_rw [show ∀ s : ℕ, q*r*(s:ℝ)/M = (q*r/M)*(s:ℝ) by intro s; ring]
  rw [← Finset.mul_sum,h]
  field_simp
  <;> ring

def normalizedMoment (k : ℕ) (U : ℝ) : ℝ := primeMoment k U / U^(k+1)

def momentDifference (k : ℕ) (U : ℝ) : ℝ := normalizedMoment k U - normalizedMoment (k+1) U

def harmonicPartial (J : ℕ) : ℝ := ∑ j ∈ range J, 1/((j:ℝ)+1)

def quadraticWeight (b : ℝ) (J : ℕ) (x : ℝ) : ℝ :=
  x*(1-x)*(1-∑ j ∈ range J, x^(j+1)/(b*((j:ℝ)+1)))

theorem moment_difference_sum (k : ℕ) (U : ℝ) :
    (∑ p ∈ primesUpTo U, ((p:ℝ)/U)^k*(1-(p:ℝ)/U)/U) = momentDifference k U := by
  have he (p : ℕ) : ((p:ℝ)/U)^k*(1-(p:ℝ)/U)/U =
      (p:ℝ)^k/U^(k+1)-(p:ℝ)^(k+1)/U^((k+1)+1) := by
    rw [div_pow]
    simp only [pow_succ,div_eq_mul_inv,mul_inv_rev]
    ring
  simp_rw [he]
  unfold momentDifference normalizedMoment primeMoment
  rw [Finset.sum_sub_distrib,←Finset.sum_div,←Finset.sum_div]

/-- The exact principal quadratic moment in subsection 9, including all J discount terms. -/
theorem quadratic_last_prime_full (b : ℝ) (J : ℕ) (U : ℝ) :
    (∑ p ∈ primesUpTo U, quadraticWeight b J ((p:ℝ)/U)/U) =
      momentDifference 1 U - ∑ j ∈ range J, momentDifference (j+2) U/(b*((j:ℝ)+1)) := by
  have hpoint (p : ℕ) :
      quadraticWeight b J ((p:ℝ)/U)/U =
        ((p:ℝ)/U)^1*(1-(p:ℝ)/U)/U -
          ∑ j ∈ range J, (((p:ℝ)/U)^(j+2)*(1-(p:ℝ)/U)/U)/(b*((j:ℝ)+1)) := by
    unfold quadraticWeight
    rw [mul_sub, mul_one, sub_div, Finset.mul_sum,Finset.sum_div]
    simp only [pow_one]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [show j+2 = (j+1)+1 by omega,pow_succ]
    ring
  simp_rw [hpoint]
  rw [Finset.sum_sub_distrib,moment_difference_sum,Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [←Finset.sum_div,moment_difference_sum]

theorem quadraticWeight_lower {b x : ℝ} {J : ℕ} (hb : 0<b) (hx : 0≤x) (hx' : x≤1) :
    (1-harmonicPartial J/b)*(x*(1-x)) ≤ quadraticWeight b J x := by
  unfold quadraticWeight harmonicPartial
  rw [Finset.sum_div,mul_comm (1-_)]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg hx (sub_nonneg.mpr hx'))
  apply sub_le_sub_left
  apply Finset.sum_le_sum
  intro j _
  rw [div_div,mul_comm b]
  exact div_le_div_of_nonneg_right (pow_le_one₀ hx hx') (by positivity)

theorem quadraticWeight_upper {b x : ℝ} (J : ℕ) (hb : 0<b) (hx : 0≤x) (hx' : x≤1) :
    quadraticWeight b J x ≤ 1/4 := by
  apply le_trans (b:=x*(1-x))
  · apply mul_le_of_le_one_right (mul_nonneg hx (sub_nonneg.mpr hx'))
    apply sub_le_self
    exact Finset.sum_nonneg (fun j _ => by positivity)
  · nlinarith [sq_nonneg (x-1/2)]

end
end ChenSections.SectionFourPrincipal
