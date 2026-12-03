import ChenSections.LowerOrdinaryProofUpperMass
import ChenSections.LowerRowProof

/-! Converting the finite conductor coefficients to the row definitions
used by the numerical certificate. -/

namespace ChenSections.LowerOrdinaryProof

open scoped BigOperators Classical
noncomputable section

theorem list_multiply_sum {R : Type*} [Semiring R] (L : List ℕ) (f : ℕ → R) (a : R) :
    (L.map (fun p => a*f p)).sum = a*(L.map f).sum := by
  induction L with
  | nil => simp
  | cons p L ih => simp [ih,mul_add]

theorem list_sum_add {R : Type*} [AddCommMonoid R] (L : List ℕ) (f g : ℕ → R) :
    (L.map (fun p => f p+g p)).sum = (L.map f).sum + (L.map g).sum := by
  induction L with
  | nil => simp
  | cons p L ih => simp [ih,add_add_add_comm]

theorem pair_sum_square {R : Type*} [CommRing R] (L : List ℕ) (f : ℕ → R) :
    2 * LowerRowProof.pairSum (fun p q => f p * f q) L =
      (L.map f).sum^2 - (L.map (fun p => (f p)^2)).sum := by
  induction L with
  | nil => simp [LowerRowProof.pairSum]
  | cons p L ih =>
    simp only [LowerRowProof.pairSum,List.map_cons,List.sum_cons,list_multiply_sum]
    rw [mul_add,ih]
    ring

theorem pair_sum_product {R : Type*} [CommRing R] (L : List ℕ) (f g : ℕ → R) :
    LowerRowProof.pairSum (fun p q => f p * g q + g p * f q) L =
      (L.map f).sum*(L.map g).sum - (L.map (fun p => f p*g p)).sum := by
  induction L with
  | nil => simp [LowerRowProof.pairSum]
  | cons p L ih =>
    simp only [LowerRowProof.pairSum,List.map_cons,List.sum_cons,list_sum_add,list_multiply_sum,ih]
    ring

theorem sum_of_nodup_list {R : Type*} [AddCommMonoid R] (L : List ℕ) (hL : L.Nodup) (f : ℕ → R) :
    ∑ p ∈ L.toFinset, f p = (L.map f).sum := by
  induction L with
  | nil => simp
  | cons p L ih =>
    have h := List.nodup_cons.mp hL
    simp [List.toFinset_cons, Finset.sum_insert, h.1,ih h.2]

private theorem rational_density_column (p : ℕ) :
    ((LowerRowProof.density p : ℚ) : ℂ) = primeDensity p := by
  simp [LowerRowProof.density,primeDensity]

/-- Exact coefficient at the trivial tail conductor for the published row. -/
theorem trivial_row_mass (T : List ℕ) (hT : T.Nodup) :
    quadraticUpper T.toFinset primeDensity = ((LowerRowProof.trivialMass T : ℚ) : ℂ) := by
  have h := pair_sum_square T LowerRowProof.density
  have hr : 1 - (∑ p ∈ T.toFinset, LowerRowProof.density p) +
        ((∑ p ∈ T.toFinset, LowerRowProof.density p)^2 - ∑ p ∈ T.toFinset, (LowerRowProof.density p)^2)/2 =
        LowerRowProof.trivialMass T := by
    simp only [sum_of_nodup_list T hT,LowerRowProof.trivialMass,LowerRowProof.blockDensity]
    linarith
  unfold quadraticUpper
  convert congrArg (fun z : ℚ => (z : ℂ)) hr using 1
  push_cast
  simp only [rational_density_column]

/-- Positive singleton coefficient after multiplication by the true
primitive character mass 1-1/(p-1). -/
theorem singleton_row_mass (T : List ℕ) (hT : T.Nodup) (p : ℕ) :
    (1-primeDensity p)*(1-(∑ r ∈ T.toFinset, primeDensity r)+primeDensity p) =
      ((LowerRowProof.singletonMass T p : ℚ) : ℂ) := by
  have he : (∑ r ∈ T.toFinset, LowerRowProof.density r) = LowerRowProof.blockDensity T :=
    sum_of_nodup_list T hT _
  have hc := congrArg (fun z : ℚ => (z : ℂ)) he
  push_cast at hc
  simp only [rational_density_column] at hc
  unfold LowerRowProof.singletonMass
  push_cast
  rw [hc,rational_density_column]

theorem pair_row_mass (p q : ℕ) :
    (1-primeDensity p)*(1-primeDensity q) = ((LowerRowProof.pairedMass p q : ℚ) : ℂ) := by
  unfold LowerRowProof.pairedMass
  push_cast
  simp only [rational_density_column]

end
end ChenSections.LowerOrdinaryProof
