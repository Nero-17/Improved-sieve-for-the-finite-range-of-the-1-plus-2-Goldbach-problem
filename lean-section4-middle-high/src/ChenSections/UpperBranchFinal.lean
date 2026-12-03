import ChenSections.UpperBranchCanonicalSwitch
import ChenSections.UpperBranchBlockBudget
import ChenSections.UpperBranchRawAP
import ChenSections.UpperErrorPrimeCount

namespace ChenSections.UpperBranchFinal
open Real Finset UpperSupport UpperSupportProof UpperBranchCanonical UpperBranchCanonicalSwitch
open UpperBranchSwitchAssembly UpperBranchRawAP UpperBranchLowConductor

/-- The switched half-charge with its actual averaged divisor coefficients
and all genuine rectangular progression discrepancies. -/
theorem switched_estimate (hpsi : IntegratedPsiBound) (N : ℕ) (hN : N≠0) (he : Even N) {L : ℝ}
    (hlog : log N=L) (hL : 4600 ≤ L)
    (hpi : ∀ x:ℝ, exp (L/3) ≤ x → ((UpperProduct.primesAtMost x).card:ℝ) ≤ (1+4/L)*x/log x)
    (hap : ∀ (x:ℝ) (r:ℕ), exp (0.089*L) ≤ x → x ≤ N → 1<r → (r:ℝ)^2 ≤ x → PrimeAPEndpoint x r) :
    ((siftedSwitchedTriples N (exp (0.089*L)) (exp (L/3))).card:ℝ)/2 ≤
      (2.109+0.000007)*(Manuscript.singularSeries N*N/L^2) := by
  apply switched_from_row hpsi N hN he hlog hL hpi _ (switched_row N hN hlog hL)
  exact UpperBranchBlockBudget.block_error N (by exact_mod_cast Nat.pos_of_ne_zero hN) hlog hL _
    (fun d hd => UpperBranchCanonicalSwitch.switched_support hpsi N he hlog hL d hd) hap

/-- Both arithmetic statements used by the upper-range assembly, in the
original prime-power variables of the manuscript. -/
theorem section_three_bounds (hpsi : IntegratedPsiBound) {center : ℝ → ℝ} (hAP : UniformAP center)
    (N : ℕ) (hN : N≠0) (he : Even N) (hL : 4600 ≤ log N)
    (hπ : |((UpperProduct.primesAtMost (N:ℝ)).card:ℝ)-center N| ≤ √N*log N/(8*Real.pi)) :
    let z := (N:ℝ)^(0.089:ℝ)
    let y := (N:ℝ)^(1/3:ℝ)
    let scale := Manuscript.singularSeries N*N/(log N)^2
    (11.2273-9.0704-0.00583)*scale < ((ordinarySurvivors N z).card:ℝ) -
        (∑ q ∈ mediumPrimes N z y, (((ordinarySurvivors N z).filter (fun m => q∣m)).card:ℝ))/2 ∧
      ((siftedSwitchedTriples N z y).card:ℝ)/2 ≤ (2.1090+0.000007)*scale := by
  have hn : 0<(N:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hN
  have hz : (N:ℝ)^(0.089:ℝ)=exp (0.089*log N) := by rw [rpow_def_of_pos hn,mul_comm]
  have hy : (N:ℝ)^(1/3:ℝ)=exp (log N/3) := by rw [rpow_def_of_pos hn]; congr 1; ring
  dsimp only
  rw [hz,hy]
  constructor
  · simpa only [show (1/3:ℝ)*log N=log N/3 by ring] using ordinary_estimate hpsi N hN he rfl hL
      (UpperErrorPrimeCount.ordinary_card_bounds hpsi N hL)
      (ordinary_ap hAP N hN he rfl hL hπ)
  · rw [show (2.1090:ℝ)=2.109 by norm_num]
    exact switched_estimate hpsi N hN he rfl hL (fun _ hx => UpperErrorPrimeCount.prime_count_above_y hpsi hL hx)
      (fun _ _ hx _ hr hrx => switched_endpoint hAP hL hx hr hrx)

end ChenSections.UpperBranchFinal
