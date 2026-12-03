import ChenSections.LowerOrdinaryProofListWeights
import ChenSections.LowerOrdinaryProofReducedUpper

/-! Evaluation of the full-list absolute remainder in terms of the
published total mass and logarithmic first moment. -/

namespace ChenSections.LowerOrdinaryProof
open LowerRowProof
open scoped BigOperators Classical
noncomputable section

private theorem real_list_sum (L : List ℕ) (f : ℕ → ℚ) :
    (((L.map f).sum : ℚ) : ℝ) = (L.map (fun p => (f p : ℝ))).sum := by
  induction L with
  | nil => simp
  | cons p L ih => simp [ih]

private theorem real_pair_sum (L : List ℕ) (f : ℕ → ℕ → ℚ) :
    ((pairSum f L : ℚ) : ℝ) = pairSum (fun p q => (f p q : ℝ)) L := by
  induction L with
  | nil => simp [pairSum]
  | cons p L ih => simp only [pairSum,Rat.cast_add,real_list_sum,ih]

private theorem pair_sum_linear (T : List ℕ) (B s : ℝ) (f g : ℕ → ℕ → ℝ) :
    pairSum (fun p q => B*f p q+s*g p q) T = B*pairSum f T +s*pairSum g T := by
  induction T with
  | nil => simp [pairSum]
  | cons p T ih =>
    simp only [pairSum,list_sum_add,list_multiply_sum,ih]
    ring

theorem row_remainder_list (q j : ℕ) (H : Finset ℕ) (T : List ℕ) (hn : T.Nodup)
    (hp : ∀ p ∈ T, 2 < p) (hden : blockDensity T < 1) :
    rowRemainder q j H T.toFinset =
      (totalMass T : ℝ)*(outerZeroBase q j+0.00001+(50/193)/2*(∑ p ∈ H, Real.log (p : ℝ))) +
      (50/193)*logMoment T := by
  let B := outerZeroBase q j+0.00001+(50/193)/2*(∑ p ∈ H, Real.log (p : ℝ))
  let s : ℝ := 50/193
  have he₀ : rowConductorCost q j H ∅ = B := by simp [rowConductorCost,B]; ring
  have hsingle (p : ℕ) : (singletonMass T p : ℝ)*rowConductorCost q j H {p} =
      B*(singletonMass T p : ℝ) + s*((singletonMass T p : ℝ)*Real.log p) := by
    simp [rowConductorCost,B,s]
    ring
  have hpairs (p : ℕ) (hpT : p ∈ T) (r : ℕ) (hrT : r ∈ T) (hne : p ≠ r) :
      (pairedMass p r : ℝ)*rowConductorCost q j H {p,r} =
        B*(pairedMass p r : ℝ) + s*((pairedMass p r : ℝ)*(Real.log p + Real.log r)) := by
    have hpr : (p : ℝ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by have := hp p hpT; omega)
    have hrr : (r : ℝ) ≠ 0 := by exact_mod_cast (show r ≠ 0 by have := hp r hrT; omega)
    simp [rowConductorCost,B,s,Finset.prod_insert,hne,Real.log_mul hpr hrr]
    ring
  unfold rowRemainder
  rw [conductor_sum_on_list T hn hp hden,he₀,
    pair_sum_congr_in T hn _ _ hpairs,pair_sum_linear]
  simp only [hsingle,list_sum_add,list_multiply_sum]
  unfold totalMass logMoment
  simp only [Rat.cast_add,real_list_sum,real_pair_sum]
  dsimp only [B,s]
  ring

end
end ChenSections.LowerOrdinaryProof
