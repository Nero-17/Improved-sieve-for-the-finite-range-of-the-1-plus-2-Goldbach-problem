import ChenSections.LowerOrdinaryProofCharacters
import ChenSections.LowerOrdinaryProofBudget

/-! The ordinary lower term from the individual quadratic character
estimates. The character sums are evaluated on the actual pruned inputs. -/

namespace ChenSections.LowerOrdinaryProof

open Manuscript LowerArithmetic PrimitiveCharacters
open scoped BigOperators Classical
noncomputable section

def headLevel (S : Finset ℕ) : ℕ := ∏ p ∈ S, p

def twistedColumn (N f : ℕ) (χ : DirichletCharacter ℂ f) : ℂ :=
  star (χ ((N : ℤ) : ZMod f)) * ∑ n ∈ prunedInputs N,
    (mangoldtWeight N n : ℂ) * χ (n : ZMod f)

def centeredColumn (N : ℕ) (S : Finset ℕ) (χ : DirichletCharacter ℂ (headLevel S)) : ℂ :=
  twistedColumn N (headLevel S) χ - (if S = ∅ then (N : ℂ)/6 else 0)

def lowerErrorFactor (S : Finset ℕ) : ℝ :=
  (50/193)*Real.log (headLevel S) - 1/16 + 0.00001 + (if S = ∅ then 0.61 else 0)

private theorem principal_mass (P : Finset ℕ) (N : ℕ) :
    (∑ S ∈ P.powerset, lowerConductorWeight P S *
      ((∑ _χ ∈ primitiveFamily (headLevel S), if S = ∅ then ((N : ℂ)/6) else 0) /
        ((headLevel S).totient : ℂ))) = ((N : ℂ)/6) * ∏ p ∈ P, (1-primeDensity p) := by
  rw [Finset.sum_eq_single ∅]
  · have hc := primitive_family_mass ∅ (by simp)
    simp only [Finset.prod_empty, Nat.totient_one, Nat.cast_one, div_one] at hc
    have hc' : (primitiveFamily 1).card = 1 := by exact_mod_cast hc
    simp [headLevel, lowerConductorWeight,hc',mul_comm]
  · intro S hS hne
    simp [hne]
  · simp

theorem centered_lower_identity (N : ℕ) :
    ((prunedLowerMass N - ((N : ℝ)/6)*lowerProduct N : ℝ) : ℂ) =
      ∑ S ∈ (LowerOrdinary.firstCellSievePrimes N).powerset,
        lowerConductorWeight (LowerOrdinary.firstCellSievePrimes N) S *
        ((∑ χ ∈ primitiveFamily (headLevel S), centeredColumn N S χ) /
          ((headLevel S).totient : ℂ)) := by
  rw [lowerProduct_eq]
  push_cast
  rw [actual_lower_primitive_sum]
  change _ - ((N : ℂ)/6)* (∏ p ∈ LowerOrdinary.firstCellSievePrimes N, (1-primeDensity p)) = _
  rw [← principal_mass, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro S _
  simp only [centeredColumn, Finset.sum_sub_distrib, sub_div, mul_sub, twistedColumn, headLevel]
  congr 8

/-- Per-conductor triangle inequality with its exact normalized
primitive-family mass. -/
theorem conductor_triangle (P S : Finset ℕ) (hS : S ⊆ P)
    (hp : ∀ p ∈ P, Nat.Prime p ∧ 2 < p) (w : DirichletCharacter ℂ (headLevel S) → ℂ)
    (bound : ℝ) (hw : ∀ χ ∈ primitiveFamily (headLevel S), ‖w χ‖ ≤ bound) :
    ‖lowerConductorWeight P S *
      ((∑ χ ∈ primitiveFamily (headLevel S), w χ) / ((headLevel S).totient : ℂ))‖ ≤
      (∏ p ∈ P, (1-1/((p : ℝ)-1))) * bound := by
  have h := (norm_sum_le _ _).trans (Finset.sum_le_sum hw)
  simp only [Finset.sum_const, nsmul_eq_mul] at h
  rw [norm_mul,norm_div,Complex.norm_natCast]
  calc
    _ ≤ ‖lowerConductorWeight P S‖ *
        (((primitiveFamily (headLevel S)).card : ℝ)*bound / ((headLevel S).totient : ℝ)) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h (by positivity)) (norm_nonneg _)
    _ = (‖lowerConductorWeight P S‖ * (((primitiveFamily (headLevel S)).card : ℝ) /
        ((headLevel S).totient : ℝ))) * bound := by ring
    _ = _ := by rw [headLevel, exact_mass_per_conductor P S hS hp]

private theorem head_card (N : ℕ) : (LowerOrdinary.firstCellSievePrimes N).card ≤ 15 := by
  unfold LowerOrdinary.firstCellSievePrimes
  refine (Finset.card_le_card (Finset.filter_subset ..)).trans ?_
  rw [LowerOrdinary.small_odd_prime_list]
  decide

private theorem head_log_sum (N : ℕ) :
    (∑ p ∈ LowerOrdinary.firstCellSievePrimes N, Real.log (p : ℝ)) ≤ 44.25 := by
  have h := Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.filter_subset (fun p => ¬p ∣ N) ((Finset.range 59).filter (fun p => p.Prime ∧ 3 ≤ p)))
    (fun p hp _ => Real.log_nonneg
      (by exact_mod_cast (Finset.mem_filter.mp hp).2.1.one_le : (1 : ℝ) ≤ p))
  apply h.trans
  rw [LowerOrdinary.small_odd_prime_list]
  have hc := LowerOrdinary.small_prime_log_sum.le
  norm_num [Finset.sum_insert] at hc ⊢
  linarith

private theorem all_error_factors_le (N : ℕ) :
    (∑ S ∈ (LowerOrdinary.firstCellSievePrimes N).powerset, lowerErrorFactor S) ≤
      2^15*(-1/16 + 0.00001 + (25/193 : ℝ)*44.25)+0.61 := by
  let P := LowerOrdinary.firstCellSievePrimes N
  have hp : ∀ p ∈ P, Nat.Prime p := fun p h => (LowerOrdinary.mem_firstCellSievePrimes.mp h).1
  change (∑ S ∈ P.powerset, _) ≤ _
  simp only [lowerErrorFactor,headLevel,conductor_error_sum P hp]
  have hpow : (2:ℝ)^P.card ≤ 2^15 := pow_le_pow_right₀ (by norm_num) (head_card N)
  have ht : (-1/16+0.00001+(25/193:ℝ)*(∑ p ∈ P,Real.log (p:ℝ))) ≤
      -1/16+0.00001+(25/193:ℝ)*44.25 := by linarith [head_log_sum N]
  have hs := mul_le_mul_of_nonneg_left ht (show (0:ℝ) ≤ 2^P.card by positivity)
  have hu := mul_le_mul_of_nonneg_right hpow
    (show (0:ℝ) ≤ -1/16+0.00001+(25/193)*44.25 by norm_num)
  linarith

/-- Exact transfer from the primitive quadratic explicit formula at each
head conductor to the complete, unpruned ordinary lower sieve. -/
theorem lower_sieve_of_individual_character_bounds (N : ℕ) (hN : 0 < N)
    (hlog : 42.83 ≤ Real.log (N : ℝ))
    (hcharacter : ∀ S ∈ (LowerOrdinary.firstCellSievePrimes N).powerset,
      ∀ χ ∈ primitiveFamily (headLevel S),
        ‖centeredColumn N S χ‖ ≤ Real.sqrt N * lowerErrorFactor S) :
    0.99944 * (((N : ℝ)/6)*lowerProduct N) < siftedProgression N 1 := by
  let P := LowerOrdinary.firstCellSievePrimes N
  have hp (p : ℕ) (h : p ∈ P) : Nat.Prime p ∧ 2 < p := by
    obtain ⟨hpr,h3,_⟩ := LowerOrdinary.mem_firstCellSievePrimes.mp h
    exact ⟨hpr,h3⟩
  have hv := lowerProduct_pos N
  have hn : 0 < (N : ℝ) := by exact_mod_cast hN
  have hsn := Real.sqrt_pos.mpr hn
  have hn_bound := congrArg (fun z : ℂ => ‖z‖) (centered_lower_identity N)
  rw [Complex.norm_real,Real.norm_eq_abs] at hn_bound
  have hquant : |prunedLowerMass N - ((N : ℝ)/6)*lowerProduct N| ≤
      lowerProduct N * Real.sqrt N * (2^15*(-1/16+0.00001+(25/193:ℝ)*44.25)+0.61) := by
    rw [hn_bound]
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ S ∈ P.powerset, (lowerProduct N)*(Real.sqrt N*lowerErrorFactor S) := by
        apply Finset.sum_le_sum
        intro S hS
        rw [lowerProduct_eq]
        exact conductor_triangle P S (Finset.mem_powerset.mp hS) hp (centeredColumn N S) _
          (hcharacter S hS)
      _ = (lowerProduct N * Real.sqrt N) * (∑ S ∈ P.powerset, lowerErrorFactor S) := by
        simp_rw [mul_assoc,Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (all_error_factors_le N) (mul_nonneg hv.le hsn.le)
  have hrec : 1 / Real.sqrt (N : ℝ) < 0.000000000502 := by
    calc
      _ = Real.exp (-(Real.log N / 2)) := by rw [Real.exp_neg,Real.exp_half,Real.exp_log hn,one_div]
      _ ≤ Real.exp ((-42.83 : ℝ) / 2) := Real.exp_le_exp.mpr (by linarith)
      _ < _ := LowerOrdinary.exp_negative_half_bound
  have hs := (div_lt_iff₀ hsn).1 hrec
  have hmargin : (2^15*(-1/16+0.00001+(25/193:ℝ)*44.25)+0.61) <
      Real.sqrt N * ((1-0.99944)/6) := by linarith
  have hm := mul_lt_mul_of_pos_left hmargin (mul_pos hv hsn)
  have hx := (abs_le.mp hquant).1
  have hsquare := Real.sq_sqrt hn.le
  apply lt_of_lt_of_le _ (prunedLowerMass_le N)
  nlinarith [congrArg (fun x : ℝ => lowerProduct N*x) hsquare]

end
end ChenSections.LowerOrdinaryProof
