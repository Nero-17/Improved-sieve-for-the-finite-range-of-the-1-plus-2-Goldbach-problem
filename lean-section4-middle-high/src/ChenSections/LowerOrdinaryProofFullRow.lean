import ChenSections.LowerOrdinaryProofRetained

/-! The normalized full-list upper row after every deleted prime of N
has been accounted for. -/

namespace ChenSections.LowerOrdinaryProof
open Manuscript
open scoped BigOperators Classical
noncomputable section

theorem row_remainder_nonnegative {q j : ℕ} (hq : 59 ≤ q) (hj : 1 ≤ j)
    (H T : Finset ℕ) (hpH : ∀ p ∈ H, 2 < p) (hpT : ∀ p ∈ T, 2 < p) :
    0 ≤ rowRemainder q j H T := by
  apply Finset.sum_nonneg
  intro E hE
  have hpr (p : ℕ) (h : p ∈ E) := hpT p (Finset.mem_powerset.mp hE h)
  exact mul_nonneg (mul_nonneg (abs_nonneg _) (survival_pos E hpr).le)
    (row_cost_positive hq hj H E (fun p h => by have := hpH p h; omega) (fun p h => by have := hpr p h; omega))

theorem sqrt_scaled_upper {N : ℕ} (hN : 0 < N) (hlo : 42.83 ≤ Real.log (N : ℝ)) :
    Real.sqrt N ≤ (N : ℝ)*Real.exp (-42.83/2) := by
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hs := Real.sqrt_pos.mpr hn
  have hr : 1/Real.sqrt (N : ℝ) ≤ Real.exp (-42.83/2) := by
    calc
      _ = Real.exp (-(Real.log N/2)) := by rw [Real.exp_neg,Real.exp_half,Real.exp_log hn,one_div]
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  have h := mul_le_mul_of_nonneg_left hr hn.le
  apply le_trans _ h
  rw [← Real.sq_sqrt hn.le]
  field_simp
  rw [Real.sqrt_sq hs.le]

theorem normalized_full_row {N q j : ℕ} (hN : 0 < N)
    (hlo : 42.83 ≤ Real.log (N : ℝ)) (hhi : Real.log (N : ℝ) ≤ 43)
    (hq : q.Prime) (hlarge : 59 ≤ q) (hj : 0 < j) (hNv : N.Coprime (q^j))
    (P H T : Finset ℕ) (hA : LowerOrdinary.firstCellSievePrimes N ⊆ P) (hH : H ⊆ P) (hT : T ⊆ P)
    (hd : Disjoint H T) (hp : ∀ p ∈ P, 2 < p) (hsum : (∑ p ∈ T, realDensity p) ≤ 1)
    (hv : (q^j).Coprime (∏ p ∈ (H ∩ LowerOrdinary.firstCellSievePrimes N) ∪
      (T ∩ LowerOrdinary.firstCellSievePrimes N), p))
    (hfull : fullOuterCharacterEstimate N q j (H ∩ LowerOrdinary.firstCellSievePrimes N)
      (T ∩ LowerOrdinary.firstCellSievePrimes N)) :
    siftedProgression N (q^j) ≤ ((N : ℝ)/6*lowerProduct N) *
      (survivalProduct H * secondOrderCoefficient T ∅ realDensity / survivalProduct P / (q^j).totient +
        (6*(2 : ℝ)^H.card * survivalProduct H / survivalProduct P * Real.exp (-42.83/2))*rowRemainder q j H T) +
      15*(Real.log N/4) := by
  let A := LowerOrdinary.firstCellSievePrimes N
  have hraw := actual_upper_amplitude hN hlo hhi hq hj hNv (H ∩ A) (T ∩ A) Finset.inter_subset_right
    Finset.inter_subset_right (hd.mono Finset.inter_subset_left Finset.inter_subset_left) hv hfull
  have hpr := principal_retained_bound P A H T hA hH hT hd hp hsum
  have hre := remainder_retained_bound hlarge hj P A H T hA hH hT hd hp
  have hpP := survival_pos P hp
  have hpA := survival_pos A (fun p h => hp p (hA h))
  have hpH := survival_pos H (fun p h => hp p (hH h))
  have hpφ : (0:ℝ) < (q^j).totient := by exact_mod_cast Nat.totient_pos.mpr (pow_pos hq.pos j)
  have h₁ : survivalProduct (H ∩ A)*secondOrderCoefficient (T ∩ A) ∅ realDensity ≤
      survivalProduct A * survivalProduct H * secondOrderCoefficient T ∅ realDensity / survivalProduct P :=
    (le_div_iff₀ hpP).mpr (by linarith only [hpr])
  have h₂ : survivalProduct (H ∩ A) * ((2:ℝ)^(H ∩ A).card*rowRemainder q j (H ∩ A) (T ∩ A)) ≤
      survivalProduct A * survivalProduct H * ((2:ℝ)^H.card*rowRemainder q j H T) / survivalProduct P :=
    (le_div_iff₀ hpP).mpr (by linarith only [hre])
  have hR := row_remainder_nonnegative hlarge hj H T (fun p h => hp p (hH h)) (fun p h => hp p (hT h))
  have hmain := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ ((N : ℝ)/6)/(q^j).totient by positivity)
  have herr := mul_le_mul_of_nonneg_left h₂ (Real.sqrt_nonneg N)
  have hs := mul_le_mul_of_nonneg_right (sqrt_scaled_upper hN hlo)
    (show 0 ≤ survivalProduct A * survivalProduct H * ((2:ℝ)^H.card*rowRemainder q j H T) / survivalProduct P by positivity)
  have ha : lowerProduct N=survivalProduct A := lowerProduct_eq N
  rw [ha]
  simp only [div_eq_mul_inv] at hraw hmain herr hs ⊢
  ring_nf at hraw hmain herr hs ⊢
  linarith only [hraw,hmain,herr,hs]

end
end ChenSections.LowerOrdinaryProof
