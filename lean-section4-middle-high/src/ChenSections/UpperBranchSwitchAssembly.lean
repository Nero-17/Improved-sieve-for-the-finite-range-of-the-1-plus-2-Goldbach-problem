import ChenSections.UpperBranchRectError
import ChenSections.UpperBranchPairBudget
import ChenSections.UpperBranchMass
import ChenSections.UpperBranchWeights
import ChenSections.UpperErrorMertens

namespace ChenSections.UpperBranchSwitchAssembly
open Real Finset UpperSupport UpperSupportProof UpperBranchProof UpperBranchRect UpperBranchWeights
open UpperBranchMass UpperMassProof UpperProduct
open scoped Classical

structure SwitchedRow (N : ℕ) (L : ℝ) (R : DivisorRow) : Prop where
  bounded : R.bounded
  upper : ∀ i ∈ occupied N (exp (0.089*L)) (exp (L/3)),
    ∀ v ∈ rectPairs N (blockStart (exp (0.089*L)) i) (blockEnd (exp (0.089*L)) (exp (L/3)) i) (exp (L/3)),
      (if rectKeep N (sievePrimes N (exp (L/3))) v then (1:ℝ) else 0) ≤
        divisorWeight R.divisors R.coefficient (fun d => Nat.ModEq d (v.1*v.2) N)
  mass : R.mass ≤ sieveProduct N (exp (L/3))*upperFunction (0.474/(1/3))

noncomputable def blockError (N : ℕ) (L : ℝ) (D : Finset ℕ) (i : ℕ) : ℝ :=
  ∑ d ∈ D, |((rectColumn N (blockStart (exp (0.089*L)) i)
    (blockEnd (exp (0.089*L)) (exp (L/3)) i) (exp (L/3)) d).card:ℝ)-
    ((rectPairs N (blockStart (exp (0.089*L)) i) (blockEnd (exp (0.089*L)) (exp (L/3)) i)
      (exp (L/3))).card:ℝ)/(d.totient:ℝ)|

/-- The numerical upper bound for the genuine switched half-charge, from
the indicated finite row and the per-rectangle estimates for its true
arithmetic progression columns. -/
theorem switched_from_row (hpsi : IntegratedPsiBound)
    (N : ℕ) (hN : N ≠ 0) (heven : Even N) {L : ℝ} (hlog : log N=L) (hL : 4600 ≤ L)
    (hpi : ∀ x : ℝ, exp (L/3) ≤ x → ((primesAtMost x).card:ℝ) ≤ (1+4/L)*x/log x)
    (R : DivisorRow) (hrow : SwitchedRow N L R)
    (hb : ∀ i ∈ occupied N (exp (0.089*L)) (exp (L/3)), blockError N L R.divisors i ≤
        72*(√N/L^6)*√(1.0001*N)+26*(1.0001*N)*L^2*exp (-0.089*L/6)) :
    ((siftedSwitchedTriples N (exp (0.089*L)) (exp (L/3))).card:ℝ)/2 ≤
      (2.109+0.000007)*(Manuscript.singularSeries N*N/L^2) := by
  let z := exp (0.089*L)
  let y := exp (L/3)
  let U := Manuscript.singularSeries N
  let D := ∑ i ∈ occupied N z y, ((rectPairs N (blockStart z i) (blockEnd z y i) y).card:ℝ)
  let E := ∑ i ∈ occupied N z y, blockError N L R.divisors i
  let I := (∫ u in (0.089:ℝ)..(1/3), log (2-3*u)/(u*(1-u))) + 2/L^2+
       (log ((1/3)/0.089)+2/L^2)*(6*log 1.0001/L+8/L^2)
  let scale := U*N/L^2
  let F := upperFunction (0.474/(1/3))
  have hL0 : 0 < L := by linarith
  have hN0 : 0 < (N:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hN
  have hU : 0.74 < U := UpperErrors.singularSeries_gt N
  have hs : 0 < scale := div_pos (mul_pos (by linarith : 0<U) hN0) (sq_pos_of_pos hL0)
  have hD0 : 0 ≤ D := sum_nonneg (fun i hi => Nat.cast_nonneg _)
  have hF : 0 ≤ F := upperFunction_nonneg (by constructor <;> norm_num [UpperSieveIntegrals.sieveParameter])
  have hfinite := switched_charge N z y (exp_pos _) (sievePrimes N y) R
    (fun p hp => (mem_filter.mp hp).2) hrow.bounded hrow.upper
  change ((siftedSwitchedTriples N z y).card:ℝ) ≤ R.mass*D+E at hfinite
  have hpairs := UpperBranchPairBudget.rectangular_pair_bound hpsi N hN0 hlog hL hpi
  change D ≤ (1.0001*(1+4/L)*N/L)*I at hpairs
  have hv := (UpperErrorMertens.ordinary_product_from_integratedPsi hpsi N y hN heven (hlog ▸ hL) (exp_pos _)
    (by dsimp [y]; rw [log_exp,hlog]; linarith)).2
  dsimp [y] at hv
  rw [log_exp,show (1:ℝ)/10^10=10^(-10:ℤ) by norm_num] at hv
  have hmain := (main_budgets L hL).2.2
  rw [show (2.1090:ℝ)=2.109 by norm_num] at hmain
  change (1+10^(-10:ℤ))*F/(2*(1/3))*1.0001*(1+4/L)*I < 2.109 at hmain
  have hmass : R.mass*D/2 ≤ 2.109*scale := by
    calc
      _ ≤ ((1+10^(-10:ℤ))*U/(L/3)*F)*((1.0001*(1+4/L)*N/L)*I)/2 := by
        apply div_le_div_of_nonneg_right _ (by norm_num)
        exact mul_le_mul (hrow.mass.trans (mul_le_mul_of_nonneg_right hv hF)) hpairs hD0
          (mul_nonneg (div_nonneg (mul_nonneg (by norm_num) (by linarith)) (by positivity)) hF)
      _ = ((1+10^(-10:ℤ))*F/(2*(1/3))*1.0001*(1+4/L)*I)*scale := by unfold scale; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hmain.le hs.le
  have herr : E/2 < 0.000007*scale :=
    UpperBranchRectError.total_remainder hN0 hL hU.le (blockError N L R.divisors) hb
  change ((siftedSwitchedTriples N z y).card:ℝ)/2 ≤ (2.109+0.000007)*scale
  linarith only [hfinite,hmass,herr]

end ChenSections.UpperBranchSwitchAssembly
