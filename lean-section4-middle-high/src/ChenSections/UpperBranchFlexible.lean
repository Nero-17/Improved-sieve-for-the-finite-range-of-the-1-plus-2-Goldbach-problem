import ChenSections.UpperBranchCanonical
import ChenSections.UpperErrorPrimeCount

namespace ChenSections.UpperBranchFlexible
open Real Finset UpperSupport UpperSupportProof UpperBranchAssembly UpperBranchCanonical UpperErrorProof

/-- The coefficient κ in the actual ordinary progression discrepancies
after the proved factor 0.305 in the support has been taken into account. -/
theorem ordinary_with_error (hpsi : IntegratedPsiBound) (N : ℕ) (hN : N≠0) (he : Even N)
    {L : ℝ} (hlog : log N=L) (hL : 4600 ≤ L) (κ E : ℝ) (hκ : 0≤κ) (hE : 0≤E)
    (hnum : 1.5*0.305*κ ≤ 0.74*67.8*E)
    (hap : ∀ d ∈ Finset.Icc 1 ⌊0.305*(√N/(L^3*√L))⌋₊, d.Coprime N →
      |((progressionPrimes N d).card:ℝ)-((ordinaryPrimes N).card:ℝ)/(d.totient:ℝ)| ≤ κ*√N*L) :
    (11.2273-9.0704-E)*(Manuscript.singularSeries N*N/L^2) <
      ((ordinarySurvivors N (exp (0.089*L))).card:ℝ) -
      (∑ q ∈ mediumPrimes N (exp (0.089*L)) (exp ((1/3)*L)),
        (((ordinarySurvivors N (exp (0.089*L))).filter (fun m => q∣m)).card:ℝ))/2 := by
  have hN0 : 0 < (N:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hN
  have hL0 : 0<L := by linarith
  have hA := UpperErrorPrimeCount.ordinary_card_bounds hpsi N (hlog ▸ hL)
  rw [hlog] at hA
  apply ordinary_from_rows_budget hpsi N _ hN he hlog hL _ E
    (mul_nonneg (mul_nonneg hκ (sqrt_nonneg _)) hL0.le) _ hA hap _ _ (ordinary_rows_tight hpsi N hN he hlog hL)
  have hs : 67.8 ≤ √L := by nlinarith [sq_sqrt hL0.le,sqrt_nonneg L]
  have hu := UpperErrors.singularSeries_gt N
  have hlS := sqrt_pos.mpr hL0
  have hfactor : 1.5*0.305*κ/√L ≤ E*Manuscript.singularSeries N := by
    apply (div_le_iff₀ hlS).mpr
    exact hnum.trans (by
      calc
        _ = (0.74*E)*67.8 := by ring
        _ ≤ (Manuscript.singularSeries N*E)*√L := mul_le_mul
          (mul_le_mul_of_nonneg_right hu.le hE) hs (by norm_num) (mul_nonneg (by linarith) hE)
        _ = _ := by ring)
  calc
    _ ≤ (3/2)*(0.305*(√N/(L^3*√L)))*(κ*√N*L) := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) (by norm_num)) (by positivity)
    _ = (1.5*0.305*κ/√L)*(N/L^2) := by
      field_simp; ring_nf; rw [sq_sqrt hN0.le]; ring
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_right hfactor (div_nonneg hN0.le (sq_nonneg L))
      convert h using 1; ring

end ChenSections.UpperBranchFlexible
