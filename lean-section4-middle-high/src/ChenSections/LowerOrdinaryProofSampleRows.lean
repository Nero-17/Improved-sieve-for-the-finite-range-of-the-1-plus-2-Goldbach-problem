import ChenSections.LowerOrdinaryProofSampling
import ChenSections.LowerOrdinaryProofBudget
import ChenSections.LowerRowProofColumns

/-! The two square rows using odd multiples, with the actual V_N and
the row weight certified in LowerRowProofColumns. -/

namespace ChenSections.LowerOrdinaryProof

open LowerArithmetic Manuscript
open scoped BigOperators Classical
noncomputable section

theorem full_small_survival_le (N : ℕ) :
    (LowerRowProof.survival LowerRowProof.smallPrimes : ℝ) ≤ lowerProduct N := by
  have hp : ∀ p ∈ (Finset.range 59).filter (fun q => Nat.Prime q ∧ 3 ≤ q), 2 < p :=
    fun _ h => (Finset.mem_filter.mp h).2.2
  have h := LowerOrdinary.survival_product_subset _ (LowerOrdinary.firstCellSievePrimes N)
    (Finset.filter_subset ..) hp
  rw [LowerOrdinary.small_odd_prime_list] at h
  rw [lowerProduct_eq]
  apply le_trans _ h
  norm_num [LowerRowProof.smallPrimes,LowerRowProof.survival,LowerRowProof.density,Finset.prod_insert]

theorem sampled_square_row {N q : ℕ} (hN : 0 < N) (he : Even N)
    (hlog : Real.log (N : ℝ) ≤ 43) (hp : q.Prime) (hq : Odd q) :
    siftedProgression N (q*q) ≤ (((N : ℝ)/6)*lowerProduct N)*
        (LowerRowProof.weight 2 LowerRowProof.oddMultiples (Real.log q)/q) + Real.log N/4 := by
  let v : ℝ := LowerRowProof.survival LowerRowProof.smallPrimes
  have hv : 0 < v := by
    norm_num [v,LowerRowProof.survival,LowerRowProof.smallPrimes,LowerRowProof.density]
  have hvs : v ≤ lowerProduct N := full_small_survival_le N
  have ha : LowerRowProof.oddMultiples.A = 43 / (2*v) := by
    simp [LowerRowProof.oddMultiples,v]
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hp.pos
  have hphi : (0 : ℝ) < (q^2).totient := by exact_mod_cast Nat.totient_pos.mpr (pow_pos hp.pos 2)
  have hphile : ((q^2).totient : ℝ) ≤ (q : ℝ)^2 := by exact_mod_cast Nat.totient_le (q^2)
  have hfrac := div_le_div_of_nonneg_left (show 0 ≤ (N : ℝ)*43 by positivity)
    (show 0 < 12*((q^2).totient : ℝ) by positivity) (show 12*((q^2).totient : ℝ) ≤ 12*(q:ℝ)^2 by linarith)
  rw [LowerRowProof.weight_per_prime q hp 2 (Or.inr rfl)]
  change _ ≤ (((N : ℝ)/6)*lowerProduct N)*(LowerRowProof.oddMultiples.A/(q^2).totient+0+0*_) + _
  rw [ha,zero_mul,add_zero,add_zero]
  calc
    _ ≤ Real.log N*((N : ℝ)/(12*(q*q : ℕ))+1/4) := siftedProgression_odd_multiples_bound hN he (hq.mul hq)
    _ = Real.log N * ((N : ℝ)/(12*(q:ℝ)^2)) + Real.log N/4 := by push_cast; ring
    _ ≤ 43 * ((N : ℝ)/(12*(q:ℝ)^2)) + Real.log N/4 :=
      add_le_add (mul_le_mul_of_nonneg_right hlog (by positivity)) le_rfl
    _ ≤ (((N : ℝ)/6)*v)*(43/(2*v)/(q^2).totient) + Real.log N/4 := by
      refine add_le_add ?_ le_rfl
      calc
        _ = ((N : ℝ)*43)/(12*(q:ℝ)^2) := by ring
        _ ≤ ((N : ℝ)*43)/(12*((q^2).totient : ℝ)) := hfrac
        _ = _ := by field_simp; ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hvs (by positivity)) (by positivity)) le_rfl

end
end ChenSections.LowerOrdinaryProof
